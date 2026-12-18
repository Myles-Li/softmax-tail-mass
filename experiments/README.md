# Variable-temperature distillation on small language models

This supplement checks two separate questions. How close is the stored tail probability to the original one? If students train on the resulting targets, do they agree more closely with the teacher? A small probability error alone cannot answer the second question.

## GPT-2 cache replay

Each column covers **16 consecutive positions × 129 queries** from one debug batch. Errors are absolute percentage points, pooled over the 2,064 pairs. The four samples are at inverse temperatures 1/2, 5/8, 7/8 and 1. Queries run from 128/256 to 256/256 inclusive. There are 50,257 vocabulary entries. The [original paper, §8](../paper.pdf) uses the same positions. This is a replay of those data with additional comparisons.

| Tail information | Readout | Field bytes | Maximum | Mean |
|---|---|---:|---:|---:|
| 4 × 16 bits | table | 8 | 0.132923 | 0.014014 |
| 4 × 16 bits | log cubic | 8 | 0.124587 | 0.014722 |
| 4 × 10 bits | table | 5 | 0.151667 | 0.042720 |
| 4 × 10 bits | log cubic | 5 | 0.223974 | 0.046492 |
| 1 × 16 bits at s = 1 | reuse the same sum | 2 | 57.187907 | 15.964878 |
| 1 × 16 bits at requested s | preplanned query | 2 | 0.020978 | 0.003628 |

The table has a smaller maximum than cubic at 10 bits and a larger maximum at 16 bits. [gpt2.py](gpt2.py) checks every method on CPU, using the complement of the head probability and the highest logit as reference. It compares the maximum, mean and location of the maximum with the binary64 GPU results. The compact table's worst row is 6 at s = 0.703125. Each number in the last line requires advance knowledge of that particular query. Repeating it for all queries would require separate writes.

The additional f32 results in [measurements.json](measurements.json) cast reconstructed inputs and coefficients for interpolation and normalization. Sums and encoding still use binary64. This does not test an end-to-end 32-bit pipeline. The original [replay.py](../replay.py) diagnostic `fixed1` keeps a *probability* constant. Here `fixed` keeps the restored *tail sum* constant while the head changes. They answer different questions.

## TinyStories study

The pilot got worse even with exact targets. In the follow-up the compact table trained a student with the same top choices as training on exact **21-class** targets, at every test position for each paired seed. Both cubic baselines also matched those choices. The full distributions differed. The tiny number of openings and the change in protocol preclude a general quality claim.

### Pilot · two test openings

| Training target | Top choice agrees with teacher | Full KL at T = 1 | Coarse KL at queries | Full KL at queries | Worst test tail error (pp) |
|---|---:|---:|---:|---:|---:|
| Original student | 58.33% | 0.872230 | 0.514434 | 0.769388 | — |
| Exact 21 classes | 52.17% | 1.068797 | 0.558520 | 0.910323 | 0 |
| Table 16 | 52.17% | 1.068682 | 0.558496 | 0.910206 | 0.093916 |
| Cubic 16 | 52.17% | 1.068743 | 0.558514 | 0.910223 | 0.224376 |
| Table 10 | 52.17% | 1.068702 | 0.558502 | 0.910223 | 0.249439 |
| Cubic 10 | 52.17% | 1.068761 | 0.558520 | 0.910239 | 0.402075 |
| Fixed sum | 51.74% | 1.135797 | 0.579061 | 0.970465 | 41.100208 |
| Full supervision | 52.52% | 0.983657 | 0.561070 | 0.818887 | — |

Full KL at T = 1 increased on both test openings with every training target. The worst compact error across **all** 1,536 rows was 0.281793 pp on training row 410. The worst test case was row 1,274 at s = 3/4. This failure with exact supervision is a reason to examine the update itself before blaming cache precision.

### Follow-up · eight test openings

| Training target | Top choice agrees with teacher | Full KL at T = 1 | Coarse KL at queries | Full KL at queries | Worst test tail error (pp) |
|---|---:|---:|---:|---:|---:|
| Original student | 59.58% | 0.840101 | 0.521104 | 0.777973 | — |
| Exact 21 classes | 60.00% | 0.840419 | 0.506298 | 0.768900 | 0 |
| Table 16 | 60.00% | 0.840416 | 0.506302 | 0.768902 | 0.099641 |
| Cubic 16 | 60.00% | 0.840419 | 0.506300 | 0.768901 | 0.244737 |
| Table 10 | 60.00% | 0.840418 | 0.506302 | 0.768902 | 0.248533 |
| Cubic 10 | 60.00% | 0.840420 | 0.506300 | 0.768900 | 0.346288 |
| Fixed sum | 60.28% | 0.842829 | 0.503589 | 0.767851 | 43.127842 |
| Full supervision | 59.93% | 0.837807 | 0.513168 | 0.766905 | — |

Here 10 and 16 denote bits per field. Full supervision uses all 50,257 target probabilities. The original student has no training target. Table and cubic runs at both widths recorded zero top-choice changes relative to the paired exact 21-class run in **both** rounds. For example, Table 10 changed 31, 30 and 30 choices out of 480 relative to the original student in the follow-up. Against the exact 21-class runs it changed 0, 0 and 0. The average change in teacher agreement corresponds to just two more agreements per 480 positions. Even the crude fixed-sum control had a slightly higher agreement rate despite sometimes missing the tail mass by over 43 pp.

**The evaluation temperature changes the conclusion.** Table 10 reduced coarse KL even at T = 1 (0.721198 to 0.716812), but its full KL at T = 1 rose slightly. Full KL went down on four of eight openings. Dropping one opening at a time gave mean changes from −0.002203 to +0.003000. At the three training queries, full KL fell on average, with six of eight openings improving and leave-one-out changes from −0.010427 to −0.007260. Full supervision lowered mean full KL at T = 1, but dropping one opening can reverse even that comparison. None of this establishes a quality benefit from compression.

**Where the compact error peaked.** The 0.265813 pp maximum across all 2,400 rows is on validation row 1,469. The 0.248533 pp test maximum occurs on row 2,132, opening 35 at s = 9/16. The teacher probability there was 0.480435 and the estimate was 0.482921. This is an error of the target supplied to the student, separate from student fit.

## How the two student experiments work

The public checkpoints are [TinyStories-28M](https://huggingface.co/roneneldan/TinyStories-28M/tree/52dabea9997faf578489d619249616926e54ed18) (teacher) and [TinyStories-1M](https://huggingface.co/roneneldan/TinyStories-1M/tree/77f1b168e219585646439073245fe87e56b3023e) (student), from [Eldan and Li](https://arxiv.org/abs/2305.07759). These are checkpoint names. Both use a 50,257-entry vocabulary. We freeze the entire pretrained student and optimize a separate clone of its output projection, **50,257 × 64 = 3,216,448 trainable scalars**. This leaves input embeddings unchanged even when initialization uses the same weights. The experiment does not train a new language model.

- [models.py](models.py) lists the openings in order. The teacher samples continuations at T = 1. Each next-token decision supplies one teacher logit vector and one frozen student hidden state at the same prefix. The horizon is fixed even after an end token. One end token was drawn in each round. The student needs no teacher input to predict at a given prefix. Evaluation still uses teacher-generated contexts and teacher scores. We did not measure autonomous student generations, human judgments, reasoning or downstream task accuracy.
- One corpus is generated per round. Three optimizer seeds reuse it. A batch contains 64 position indices sampled with replacement. Each position independently receives a uniform inverse temperature from 9/16, 12/16, 15/16. These are off the four **measurement** nodes but on the shared coefficient grid. All methods for a seed use the same indices and temperatures and start from the same projection. There is no temperature-squared factor or hard-label loss.
- Each compressed target uses the teacher's top 20 IDs and head logits relative to rank 20. Stable sorting breaks ties by ID. The last target component is the total remaining probability. [targets.py](targets.py) writes and reads the actual byte fields via [cache.py](../cache.py), checks against nearest-even rounding on these inputs and cross-checks the direct targets against a full softmax. The two interpolators at each width use identical restored fields. Cubic interpolates log tail sums with a floor of 1e-14 for the student experiments. The fixed control reuses the square-root-coded tail sum at s = 1. The student also uses the **teacher's IDs** to build the 21 classes. Its other logits enter through log-sum-exp. We fit cross-entropy to these soft targets. The additional full control fits full-vocabulary cross-entropy at the same temperatures.
- Initialization, inference, losses and fused AdamW updates use float32 with TF32 matrix multiplication disabled. Moment computation and reconstruction use binary64 followed by a float32 target. AdamW uses betas (0.9, 0.999), epsilon 1e-8 and zero weight decay. The batched model uses unscaled GPT-Neo attention, a causal mask, tanh GELU and sequences short enough that the local attention window never truncates them. On each initial prompt a separate double-precision forward with split projections and scaled-dot-product attention at scale 1 checks both models against the batched forward. The recorded maximum TV is below 0.00001 in both rounds. Both paths use the same pinned parameters. This is an internal diagnostic.
- Pilot sampling seed 7721, optimizer seeds 211–213. Eight openings, eight continuations each, 24 decisions per continuation. Train on openings 0–5 (1,152 rows), test on 6–7 (384 rows). A fixed 160 steps at learning rate 0.00035, without validation.
- Follow-up sampling seed 99128, optimizer seeds 511–513. Forty different openings, three continuations each, 20 decisions per continuation. Train on 0–23 (1,440 rows), validate on 24–31 (480), test on 32–39 (480). Candidates for every method include doing nothing and training at 0.00001 or 0.00005 for 20, 50 or 100 steps. Minimize exact 21-class validation KL averaged over the three queries, retaining the earlier candidate on a tie. This criterion also applies to full supervision. It may favor the coarsened objective. All 21 follow-up selections chose 100 steps at 0.00005. The second protocol was designed after observing the first. Several factors changed together. The matched-temperature diagnostics and full-supervision control were added after reviewing the initial results.

## Reading the evidence

All KL values measure divergence from teacher to student in nats (lower is better). Evaluation uses teacher probabilities computed directly from the logits, without tail coding. Full KL covers all tokens. Coarse KL groups the tail of both models using the teacher's partition. The original evaluation paired full KL at T = 1 with coarse KL averaged over the three training queries. We also report the crossed comparisons. Top choice is the student's argmax over the entire vocabulary compared with the teacher's argmax at T = 1. It is a measure of agreement. No ground-truth labels are involved.

The JSON lists per-opening test means in split order. The field `metrics` specifies the column order. Suffixes 9, 12 and 15 refer to numerators over 16. Read `changed_vs_exact` as counts by test opening relative to the seed-matched student trained on exact 21-class targets. `changed_vs_base` compares predictions with the original student. Rows are ordered by opening, step, then continuation. Tail errors include the worst row, opening, inverse temperature, truth and estimate in each split. Values marked `all` include training. Zero-based indices are used throughout.

Averages weight each opening equally, then average optimizer seeds. Each opening has the same number of rows. The first position is shared by all continuations from an opening. There are 358 distinct test prefixes in the pilot and 446 in the follow-up. Removing one opening is a sensitivity check. These rows are correlated, and neither the three seeds nor the temperature grid multiply the number of independent test openings. No population confidence interval or significance claim is intended.

## Cost and limitations

Five bytes cover four packed 10-bit **tail fields only**. Eight bytes cover four 16-bit fields. Saving three bytes reduces these fields by 37.5%. As a concrete accounting example, 20 uint16 IDs and 20 float32 relative logits would add 120 bytes to either choice before alignment, metadata and indexing. Their rounding would need separate analysis. The proof assumes exact relative head values. The shared table is 1,040 bytes as int32. Preplanned queries may use a single field. All methods still need to score the head and train the student.

| Round | Generate and check prefixes | Build targets and evaluate original | Fit, select and evaluate all methods | Peak allocated GPU memory |
|---|---:|---:|---:|---:|
| Pilot | 4.560 s | 0.633 s | 10.211 s | 835.19 MiB |
| Follow-up | 15.903 s | 0.990 s | 14.044 s | 1,167.91 MiB |

These are single, synchronized wall-clock observations for the archived run. They include safety checks within each phase and first-use overheads. Peak allocated memory is the PyTorch allocation counter, excluding driver and allocator reserves. Model loading, downloads and the separate GPT-2 pass are excluded. Teacher logits, hidden states and all targets coexist in memory for comparison. We did not benchmark a streaming store, disk I/O, retokenization, an end-to-end training speedup or a memory reduction in this implementation. Runtime varies with clocks and load. Full supervision also consumes more target information than the cache methods.

## Reproduction

**Offline, Python 3.11+ with assertions.** From the repository root run

```sh
python -B experiments/report.py
```

This recomputes the tables from saved per-opening values, checks the selected checkpoints against the complete grid, and checks the sizes, indices and maxima. It does not recreate any model outputs.

**Independent GPT-2 check, CPU.** Use an empty external directory. The first command downloads the first 3,219,520 bytes of a pinned [llm.c debug fixture](https://huggingface.co/datasets/karpathy/llmc-starter-pack/tree/3f334304c1d7897581792d5e982ed7f86b69f468). It rejects a full response. The second command uses only Python's standard library.

```sh
python -B experiments/assets.py ../tail-inputs --gpt2-only
python -B experiments/gpt2.py ../tail-inputs
```

**Optional GPU replay.** Use one idle NVIDIA GPU as device 0 with nvidia-smi. The tested setup was Windows, RTX 4060 Laptop GPU (8 GB), Python 3.12.9, PyTorch 2.15.0+cu132 and NumPy 2.3.3. Use an appropriate CUDA-enabled PyTorch build. No Transformers installation, external repository, compiler or private checkpoint is required. The runner checks for competing compute, free memory and temperature. Use a fresh output name and keep downloaded assets outside this repository.

```sh
python -B experiments/assets.py ../tail-inputs
python -B experiments/assets.py ../tail-inputs --verify-only
python -B experiments/run.py ../tail-inputs ../fresh.json
python -B experiments/report.py ../fresh.json
```

[assets.py](assets.py) lists the exact revisions, lengths and SHA-256 values. The six inputs use about 295 MB in total. Already verified files are reused. Missing inputs are downloaded without a moving-branch fallback. A bad digest stops the run. PyTorch loads only the verified weights with `weights_only=True`. The BPE reader supports just the ASCII vocabulary of these openings. For an exact comparison check the per-round `suffix_sha256` first. It covers generated token IDs in prompt, continuation and step order as little-endian int64. Sampling and floating point may vary across hardware and library versions. A different hash means different evaluation contexts. Even on matching corpora, small arithmetic or reduction differences can affect the last reported digits.

### Sources and scope of reuse

The first eight prompt inputs follow [Finite Label Selection, runtime/accelerator.py](https://github.com/Myles-Li/finite-label-selection/blob/8bec04274e2f2e3624d1aea6e671b2cdb0f69061/runtime/accelerator.py). Copyright (c) 2026 Finite Label Selection contributors. The [upstream MIT terms](https://github.com/Myles-Li/finite-label-selection/blob/8bec04274e2f2e3624d1aea6e671b2cdb0f69061/LICENSE) are reproduced in the [MIT notice](../LICENSE-MIT) with the project notice there and the upstream copyright here. Retain both. The remaining openings were written for the follow-up. This implementation independently runs the two protocols and adds matched diagnostics. No other repository is read at runtime.

The [TinyStories-1M maintainer's response](https://huggingface.co/roneneldan/TinyStories-1M/discussions/15) identifies MIT terms for the student. We found no explicit license field for the pinned teacher. We make no redistribution grant for third-party inputs. Check the named providers' terms before use. The supplement includes the short prompt strings and numerical metrics. It excludes model files, tokenizer files, generated continuations, training corpora and arrays of teacher logits. Original software uses MIT and documentation uses CC BY 4.0, as detailed [at the repository root](../README.md#license-and-attribution). The recorded numerical observations are supplied for verification.
