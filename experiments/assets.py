"""Fetch only pinned public artifacts. All training inputs stay outside the repository."""
import argparse
import hashlib
import os
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.request import Request, urlopen

REVS = {1: "77f1b168e219585646439073245fe87e56b3023e",
        28: "52dabea9997faf578489d619249616926e54ed18"}
FILES = {
    "1-config.json": (1021, "ff74c30d5ebb5ab1da0f2ea479adf7197c504b42b5522a858c334ab91ed4958c"),
    "1-tokenizer.json": (2107652, "f6ed3d307010c244c22aeffbde05f419cf277c23e64cf98b673cac5449cfeff5"),
    "1-pytorch_model.bin": (48578813, "07f9609ea882b8163ff3b23d40e2b82cb715d409631beb15c84b164f3877dae7"),
    "28-config.json": (1161, "a35a45b75a087a859ba85369a7721a229813810c6c8059641fe753e7b53aeed1"),
    "28-pytorch_model.bin": (241547069, "8ddd260f51b439744c8cc785b5516327d4bf32e31ccbfa9009bfadf12557fcf5"),
    "gpt2-16.bin": (3219520, "bcd9ee9de9278d204e68219a65613f9d3cd61c4ab9cf208d055714fbb47c97de"),
}
PACK = ("https://huggingface.co/datasets/karpathy/llmc-starter-pack/resolve/"
        "3f334304c1d7897581792d5e982ed7f86b69f468/gpt2_124M_debug_state.bin")


def verify(path, key):
    size, digest = FILES[key]
    with path.open("rb") as src:
        if path.stat().st_size != size or hashlib.file_digest(src, "sha256").hexdigest() != digest:
            raise ValueError(f"Wrong length or SHA-256 for {key}")


def fetch(directory, key):
    final = directory / key
    if final.exists():
        verify(final, key)
        return
    directory.mkdir(parents=True, exist_ok=True)
    n = FILES[key][0]
    if key == 'gpt2-16.bin':
        request = Request(PACK, headers={"Range": f"bytes=0-{n-1}"})
    else:
        m, name = key.split("-", 1)
        url = f"https://huggingface.co/roneneldan/TinyStories-{m}M/resolve/{REVS[int(m)]}/{name}"
        request = Request(url)
    with urlopen(request, timeout=60) as response:
        if key == "gpt2-16.bin":
            if response.status != 206 or not response.headers.get("Content-Range", "").startswith(f"bytes 0-{n-1}/"):
                raise ValueError("Refusing an unbounded GPT-2 download")
        elif response.status != 200:
            raise ValueError(f"Unexpected HTTP status {response.status}")
        with NamedTemporaryFile(dir=directory, delete=False) as stream:
            temp = Path(stream.name)
            try:
                while block := response.read(262144):
                    if stream.tell() + len(block) > n:
                        raise ValueError("Oversized input")
                    stream.write(block)
                stream.close()
                verify(temp, key)
                os.replace(temp, final)
            finally:
                stream.close()
                temp.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--gpt2-only", action="store_true")
    args = parser.parse_args()
    for key in FILES:
        if args.gpt2_only and key != "gpt2-16.bin":
            continue
        if not args.verify_only:
            fetch(args.directory, key)
        verify(args.directory / key, key)
        print("verified", key)
