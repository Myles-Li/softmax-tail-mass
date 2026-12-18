"""Minimal inference for the two pinned GPT-Neo checkpoints. No remote model code."""
import hashlib
import json
import re

import torch
import torch.nn.functional as F

# Eight prompt strings follow Finite Label Selection, runtime/accelerator.py.
# Copyright (c) 2026 Finite Label Selection contributors. See ../LICENSE-MIT.
PILOT = (
    "Once upon a time there was a little",
    "Mia looked out the window and saw",
    "The dog found a red ball in the",
    "One day a little bird flew into",
    "Tom wanted to help his friend but",
    "The children ran to the park and",
    "Lucy was very happy because",
    "When the sun went down the little",
)
HOLDOUT = (
    "A little turtle went to the river",
    "Yesterday two cats wanted to play",
    "In a small village there lived a",
    "Ben woke up and opened the door",
    "The old lady made a big",
    "Sam looked for his missing shoe",
    "It was a cold winter morning",
    "Max and Lily built a new",
    "The rain had finally stopped and",
    "Every evening the little bear would",
    "Jack had a very good idea",
    "In the forest a hungry fox",
    "The red kite flew over the",
    "A kind farmer had three little",
    "They waited for the train to",
    "On Monday the sun was shining",
    "Sue heard a noise in her",
    "The green frog sat by a",
    "After dinner the family decided to",
    "Kate and Bob were best friends",
    "Mother told a funny story about",
    "A horse walked slowly down the",
    "Two children stood beside the old",
    "The tiny fish was afraid of",
    "A curious puppy found something under",
    "They were happy to see their",
    "Under the bridge there was a",
    "Grandpa and Anna planted a little",
    "Sam put the book on the",
    "It was time to go home",
    "One little bird did not know",
    "The mouse could smell some cheese",
    "There was a strange sound outside",
    "Dad was making pancakes for the",
    "Billy loved to jump in the",
    "Three ducks found a shiny stone",
    "The wind carried the balloon far",
    "When she arrived at the farm",
    "Leo was too small to reach",
    "A little girl had a dream",
)


def encode_prompts(path, prompts):
    # GPT-2 byte-level BPE restricted to the alphabet of this experiment.
    model = json.loads(path.read_bytes())["model"]
    rank = {tuple(v.split()): i for i, v in enumerate(model["merges"])}
    encoded = []
    for phrase in prompts:
        if not re.fullmatch("[A-Za-z]+( [A-Za-z]+)*", phrase):
            raise ValueError("Only simple ASCII prompts are supported")
        ids = []
        for i, word in enumerate(phrase.split()):
            symbols = list(("Ġ" if i else "") + word)
            while len(symbols) > 1:
                candidates = [(rank[pair], pair) for pair in zip(symbols, symbols[1:]) if pair in rank]
                if not candidates:
                    break
                _, pair = min(candidates)
                next_symbols = []
                pos = 0
                while pos < len(symbols):
                    size = 2 if tuple(symbols[pos:pos+2]) == pair else 1
                    next_symbols.append("".join(symbols[pos:pos+size]))
                    pos += size
                symbols = next_symbols
            ids.extend(model["vocab"][part] for part in symbols)
        encoded.append(ids)
    return encoded


class Neo:
    def __init__(self, directory, model_id, device):
        cfg = json.loads((directory / f"{model_id}-config.json").read_bytes())
        assert (cfg["model_type"], cfg["activation_function"], cfg["vocab_size"]) == ("gpt_neo","gelu_new",50257)
        self.shape = (cfg["hidden_size"],)
        self.heads = cfg["num_heads"]
        self.window = cfg["window_size"]
        self.eps = cfg["layer_norm_epsilon"]
        state = torch.load(directory / f"{model_id}-pytorch_model.bin",
                           mmap=True, map_location="cpu", weights_only=True)
        self.params = {k.removeprefix("transformer."): w.to(device) for k,w in state.items()
                       if not k.endswith((".attention.bias", ".masked_bias"))}
        self.head = self.params.get("lm_head.weight", self.params["wte.weight"])
        self.layers = [f"h.{i}." for i in range(cfg["num_layers"])]
        self.qkv = [torch.cat(self.projections(layer)) for layer in self.layers]

    def projections(self, layer):
        return [self.params[layer+"attn.attention."+key+"_proj.weight"] for key in "qkv"]

    def hidden(self, ids, reference=False):
        batch, length = ids.shape
        if length > self.window:
            raise ValueError("Prefix exceeds the local attention window")
        dtype = torch.float64 if reference else torch.float32
        def get(key):
            return self.params[key].to(dtype)
        def norm(x, key):
            return F.layer_norm(x, self.shape, get(key+".weight"), get(key+".bias"), self.eps)
        def linear(x, key):
            return F.linear(x, get(key+".weight"), get(key+".bias"))
        x = self.params["wte.weight"][ids].to(dtype) + self.params["wpe.weight"][:length].to(dtype)
        mask = torch.ones(length,length,device=x.device,dtype=torch.bool).triu(1)
        for layer, packed in zip(self.layers, self.qkv):
            z = norm(x, layer+"ln_1")
            if reference:
                # Double precision, separate projections, independent attention kernel.
                qkv = [F.linear(z, w.double()).view(batch,length,self.heads,-1).transpose(1,2)
                       for w in self.projections(layer)]
                att = F.scaled_dot_product_attention(*qkv, is_causal=True, scale=1.0)
            else:
                triple = F.linear(z, packed).view(batch,length,3,self.heads,-1)
                q,k,v = triple.permute(2,0,3,1,4).unbind(0)
                dots = (q @ k.transpose(-1,-2)).masked_fill(mask, -torch.inf)
                att = dots.softmax(-1) @ v
            x = x + linear(att.transpose(1,2).reshape_as(x), layer+"attn.attention.out_proj")
            z = linear(norm(x, layer+"ln_2"), layer+"mlp.c_fc")
            x = x + linear(F.gelu(z, approximate="tanh"), layer+"mlp.c_proj")
        return norm(x, "ln_f")[:, -1]


def digest(tensor):
    return hashlib.sha256(tensor.detach().cpu().contiguous().numpy().tobytes()).hexdigest()


@torch.no_grad()
def generate(directory, teacher, student, second, check):
    prompts, repeats, steps, seed = (HOLDOUT,3,20,99128) if second else (PILOT,8,24,7721)
    inputs = encode_prompts(directory / "1-tokenizer.json", prompts)
    torch.manual_seed(seed)
    device = teacher.head.device
    laws, features, sequences = [], [], []
    prefixes, unique, max_tv = set(), [], 0.
    for j, prompt in enumerate(inputs):
        if j % 8 == 0:
            check()
        ids = torch.tensor(prompt,device=device).unsqueeze(0).expand(repeats,-1)
        for m in (student,teacher):
            ref = F.linear(m.hidden(ids[:1], True), m.head.double()).softmax(-1)
            fp = F.linear(m.hidden(ids), m.head)[:1].double().softmax(-1)
            gap = float((fp-ref).abs().sum()/2)
            assert gap < 0.001
            max_tv = max(max_tv,gap)
        for _ in range(steps):
            logits = F.linear(teacher.hidden(ids),teacher.head)
            laws.append(logits)
            features.append(student.hidden(ids))
            ids = torch.cat([ids,torch.multinomial(logits.softmax(1),1)],dim=1)
        suffix = ids[:,len(prompt):].cpu()
        sequences.append(suffix)
        current = {tuple(prompt + row[:i]) for row in suffix.tolist() for i in range(steps)}
        assert prefixes.isdisjoint(current)
        unique.append(len(current))
        prefixes.update(current)
    tokens = torch.stack(sequences)
    return torch.cat(laws), torch.cat(features), {
        "sampling_seed": seed, "suffix_sha256": digest(tokens), "eos_count": int((tokens==50256).sum()),
        "unique_prefixes_by_prompt": unique, "prefix_tv_max": max_tv,
        "prompt_count": len(inputs), "repeats": repeats, "steps": steps}
