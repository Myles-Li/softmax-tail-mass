# Softmax tail mass at variable temperature

A teacher scores a training prefix once. One student uses the scores as they are. Another wants a softer distribution. The same twenty tokens stay on top, but the probability of **everything else** can change sharply. How much extra information lets both students reuse the same cache?

**Four sampled sums suffice. Three fail even with exact readings.** Each sum combines the remaining tokens at one temperature. This sample count applies to 100,000 tokens, exact relative logits for the top 20, and fixed global sampling points including both endpoints of the temperature interval [1, 2]. The goal is an absolute error of at most one percentage point for every row and every temperature. [EULLM already stores multiple normalizers](https://github.com/eullm/eullm/pull/427) for a fixed menu. We cover the entire interval and rule out every placement of the third sample under these assumptions.

- **Lower bound.** [Two finite rows](Collision.lean) can give identical readings at all three chosen temperatures while differing elsewhere by more than 2.8 percentage points. Even a nonlinear decoder must miss one answer by over 1.4 points.
- **Upper bound.** The [decoder](cache.py) and [table](weights.txt) limit error to 0.876 percentage points with four rounded sums, allowing for quantization in exact arithmetic. The original square-root codes take 8 bytes per row. A second logarithmic format uses **5 bytes for the tail alone**. Both exclude the head, IDs, indexing and alignment. Optimal bit cost remains open.
- **Evidence.** [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Build instructions](BUILD.md) · [Lean scope](#lean-scope) · [Independent arithmetic](crosscheck.py). The [v1.1 experiments](experiments/README.md) are a separate supplement.

**Version 1.4** gives the paper a new layout with the official JMLR preprint style. The mathematics, numerical results, proof files and experiments are unchanged from [v1.3](https://github.com/Myles-Li/softmax-tail-mass/releases/tag/v1.3). This is an independent preprint.

**Version 1.3** extended the [Lean proofs](Bounds.lean) to cover the five-byte encoding through the final probability bound. The same table serves both formats. Version 1.2 used native evaluation for one large computation. The v1.3 proof replaces it with a comparison at each end of short intervals, checked by the Lean kernel. The [axiom report](lean-results.txt) lists only standard axioms. A [boundary example](compact_check.py) shows why the real-arithmetic guarantee still needs care in floating point.

## What happened in student training?

The [v1.1 experiments](experiments/README.md) include **both** a failed pilot and a follow-up with different openings. We trained only a copy of the TinyStories-1M output projection against a TinyStories-28M teacher. The pilot reduced agreement with the teacher's first choice from 58.33% to 52.17% even with exact 21-class targets.

Here the 21 classes are the teacher’s twenty leading tokens and a single “other” category. In the follow-up, the 5-byte method and those exact targets led to the same first choice at every paired test position, across all three training seeds. Simple log-cubic interpolation did too. Agreement with the teacher averaged 60.00%, compared with 59.58% before training. The gap between the teacher’s and student’s full distributions (KL, lower is better) at temperature 1 rose slightly for the compressed targets, though it fell on average at the three training temperatures. The 480 test positions came from just **eight openings**. This provides no reliable evidence of a quality or speed gain.

On [16 GPT-2 positions at 129 queries](experiments/README.md#gpt-2-cache-replay), the maximum tail error was 0.152 percentage points for the 5-byte table versus 0.224 for interpolation with the same fields. At 8 bytes, interpolation had the smaller observed maximum. It can still miss by over 1.6 points on a [two-level input](crosscheck.py). Use the table when the all-input bound matters. A single preplanned temperature needs only one field.

## Minimal reproduction

Use Python 3.11 or later with assertions enabled. Run from this directory. These commands are offline and require only the standard library.

```sh
python -B verify.py
python -B crosscheck.py
python -B softcheck.py
python -B segments.py
python -B compact_check.py
python -B menus.py
python -B cache.py
python -B intervals.py
python -B audit.py
python -B replay.py
python -B experiments/report.py
```

- [verify.py](verify.py) and [crosscheck.py](crosscheck.py) use separate arithmetic and positivity tests. Expect 952 and 6 prefix-test cells, then 386 and 4 Bernstein cells. [softcheck.py](softcheck.py) checks all 260 integers against the embedded table and reproduces the prefix partitions for two sets of constants. Use `--json` for the full lists.
- [segments.py](segments.py) regenerates the 5,939 intervals in the Lean proof. The largest pair of lists uses 149 intervals at exponent 70. [compact_check.py](compact_check.py) tests both sides of all 1,016 reachable thresholds, field order, pack and restore, and endpoint sums. All these checks are offline.
- The remaining checks include three menu collisions, two byte lengths, interval and rounding checks, 46 stress rows, 128 synthetic rows and a separate audit of [saved measurements](experiments/measurements.json). See the [original outputs](results.txt) and [v1.3 checks](checks.txt). The [experiment instructions](experiments/README.md#reproduction) cover independent GPT-2 checks and optional GPU replay.

SHA256SUMS lists the other files. On Unix run `sha256sum -c SHA256SUMS` with unmodified line endings.

## Use

Rank with stable token IDs. Subtract the twentieth logit. For each remaining relative logit x, form exp(x/8) and accumulate its fourth, fifth, seventh and eighth powers **over the tail only**. These sums correspond to temperatures 2, 8/5, 8/7 and 1 in that order. Keep the first twenty IDs and relative logits separately. Do not treat absolute top probabilities as additional free data.

```python
from cache import encode, decode, NODES
from math import exp

# Twenty tied head logits, four more tied tokens and 99,976 lower logits.
head = [0.0] * 20
r = [4 + 99976 * exp(-14*s) for s in NODES]
for compact in (False, True):
    fields = encode(r, compact)
    print(len(fields), decode(head, fields, 1/1.4))
```

The default path uses ordinary floating point. The four uint16 values are little endian. Compact values use four consecutive unsigned 10-bit fields with the first field above (T=2) in the least significant bits, then little-endian byte order. The compact base is 1.0114. The decoder takes **inverse** temperature. The table has 65 rows, each divided by 100000000, and is shared across positions. Use the two nearest bracketing rows for the query and clip after combining the restored values. `guarded` can constrain a preferred probability using the same certificate.

**When one code matters.** Use `encode_exact_sums` for four supplied rational sums. It accepts a binary float as the rational number it represents. On CPython 3.13.7 on Windows x64, the ordinary logarithm-based encoder returned 0 at the input below, just above the threshold for code 1. This is a discrepancy in a field. It does not show a violation of the probability tolerance. Floating results may vary by platform.

```python
from cache import encode_exact_sums, exact_decode
from fractions import Fraction as Q

r = Q(6553029368291227, 2**60)
data = encode_exact_sums([r] * 4, compact=True)
assert len(data) == 5 and int.from_bytes(data, "little") % 1024 == 1
print(float(exact_decode(20, data, Q(3, 4))))
```

These four identical inputs exercise the field format alone. For a realizable case, [compact_check.py](compact_check.py) takes twenty zero head logits and 99,980 equal tail logits, each 8 times the natural logarithm of 4584488349663390213 / 2⁶⁵. We computed the four sums as rational powers. The exact codes were (283, 121, 4, 1), unchanged if those sums were first rounded to binary64. The floating encoder on those same binary64 inputs gave (283, 121, 4, 0). Using exact decoding at T=1, the errors were 0.02856 and 0.02841 percentage points, respectively. In this case the changed code even reduced the error slightly. Exact encoding cannot reverse earlier arithmetic errors.

Use [intervals.py](intervals.py) to audit rational inputs, with nonnegative tail gaps measured **below** the twentieth score. It returns a code only when interval endpoints agree and raises on unresolved boundaries. `certified_read` uses rational arithmetic and a probability enclosure. It raises if the width exceeds 0.000001. The theoretical format rounds exact half steps upward. Binary64, approximate sums, reordered tokens and rounded head logits need their own error accounting.

## Replay details

[replay.py](replay.py) compares four-field interpolation, alternative quantization, a preplanned query and the two table formats. All reported scalar errors are in **percentage points**. The fixed1 diagnostic reuses a T=1 probability for other queries. Its error measures the cost of changing a target while ignoring the change. A genuinely fixed-temperature task has no such mismatch. The planned oracle stores one sum at the requested temperature, with advance knowledge for each test. Worst examples are indexed from zero. Stress row 45 is the rational log-cubic counterexample.

Optional online checks use a small HTTP range from the public [llm.c starter pack](https://huggingface.co/datasets/karpathy/llmc-starter-pack/tree/3f334304c1d7897581792d5e982ed7f86b69f468). Each reads 3,219,520 bytes in memory and refuses a full response. The header, length and SHA-256 are checked. See [write_state](https://github.com/karpathy/llm.c/blob/master/train_gpt2.py) for the layout. The first 16 positions from one debug batch have 50,257 logits each. These are correlated checks, not an independent corpus study. The first replay used 65 queries. The final run includes 64 additional midpoints. Two worst table cases are also audited with integer enclosures.

```sh
python -B replay.py --real
python -B audit.py --real
```

No data download is needed to verify the theorem. The [optional design script](design.py) reproduces the search with NumPy 2.3.2 and SciPy 1.16.2 (CPython 3.13.7). Run `python -B design.py` to print candidates. Solver changes can alter coefficients. For a replacement table, update both copies, regenerate the endpoint lists with `python -B segments.py --print` and rerun all checks. The generator uses binary search as a heuristic. A failed search alone proves no impossibility. Neither the search nor the training positions are an input to the proof once the table is fixed.

## Lean scope

> *I need someone to Lean on*

[Bounds.lean](Bounds.lean) contains two explicit decoder theorems. Both assume twenty nonnegative head logits and 99,980 nonpositive tail logits relative to rank twenty. The reader uses only the query, head sum and stored fields. Both results cover every inverse temperature `s` in [1/2, 1], including the last cell at `s = 1`.

| Format | Capacity and restoration | Uniform error theorem |
|---|---|---|
| 4 × 16-bit square-root codes | `Tail.quant`, `TableReplay.codes_fit` | `TableReplay.decode_bound` |
| 4 × 10-bit logarithmic codes in five bytes | `Compact.threshold`, `Compact.ratio`, `Compact.roundtrip`, `Compact.recovered` | `Compact.decode_bound` |

In an existing built Mathlib checkout at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with Lean 4.36.0, use the following commands with the source paths resolved relative to your checkout. No project-specific Lean modules are required.

```sh
lake env lean -j1 /path/to/Collision.lean
lake env lean -j1 /path/to/Bounds.lean
```

Equivalently, export the built checkout's LEAN_PATH and run `lean -j1` on each file. The [recorded output](lean-results.txt) uses the same sources on standard input with `lean -j1 --stdin`. These are local checks. The two files are self-contained apart from Mathlib.

**What the checks rely on**

- [Collision.lean](Collision.lean) proves `Tail.exact_obstruction` and `Tail.rounded_obstruction` for every third location and decoder, with a common head sum of twenty and lists of 99,980 nonpositive relative logits. The paper explains sorting and token IDs. `Tail.menu` checks integer identities for a separate menu of temperatures 1, 2 and 4.
- `TableReplay.chain_ok` proves coverage using tangents for positive coefficients and chords for negative ones. The degree stays at most 128. `row_ok` handles both signs, and `table_from_checks` reduces the shared condition to all 65 rows. The interval lists are untrusted witnesses. Each row uses `decide +kernel`. The result `table_verified` supplies the table condition to both decoders. Section 11 of the paper derives the test.
- `Compact.tie` treats exact half steps. `Compact.sharp` and `Compact.last` show the largest reachable code is 1016. `Compact.roundtrip` covers all four-tuples of ten-bit integers, including the seven unused values in each field. The bytes have type `Fin 5 → Fin 256`. The ten comparisons of `Compact.locate` implement the same half-step rule by binary search. `Compact.store_eq` proves equality of the five bytes and `Compact.search_bound` gives the bound directly for this version. `Compact.probe` checks the exact code of the rational example above.
- `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` or a subset for all listed results. This removes the native evaluation axiom of [v1.2](https://github.com/Myles-Li/softmax-tail-mass/tree/v1.2). No separate independent kernel was run. The Python programs, machine arithmetic, mapping of token IDs and training experiments remain outside these proofs.

## Rebuild the paper

Use [paper.tex](paper.tex) for the current [13-page PDF](paper.pdf). With Python 3.11+ and Tectonic on PATH, run these commands from the repository root.

```sh
python -m pip install -r requirements.txt
python -B build.py --fetch-style --output rebuilt.pdf
python -B check_pdf.py rebuilt.pdf
```

The first build needs the external style and TeX resources. [Build notes](BUILD.md) give the pinned style URL and checksum, offline steps and PDF checks. These tools are optional for the mathematical checks. We retain [paper.typ](paper.typ) to preserve earlier links. It builds the [v1.3 PDF](https://github.com/Myles-Li/softmax-tail-mass/releases/download/v1.3/softmax-tail-mass-v1.3.pdf) using the [archived instructions](https://github.com/Myles-Li/softmax-tail-mass/blob/v1.3/README.md#rebuild-the-paper).

## License and attribution

The original research code in Python and Lean, runnable snippets, and coefficient table are covered by [MIT](LICENSE-MIT). Preserve the notice and license when distributing copies or substantial portions. The preprint build and PDF checking scripts and the underlying LaTeX starter carry their own [MIT notice](STYLE-LICENSE). The original paper text, typesetting source and rendered paper, the READMEs, build notes and output descriptions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the paper and proofs by title and version (v1.4) with the [project URL](https://github.com/Myles-Li/softmax-tail-mass), or cite the [experimental supplement at v1.1](https://github.com/Myles-Li/softmax-tail-mass/tree/v1.1) by title, version and source URL. Retain notices and indicate changes. See also [prompt attribution and external inputs](experiments/README.md#sources-and-scope-of-reuse). Checksums and numerical facts identify the version. Third-party publications, fonts, dependencies, data and linked projects remain subject to their own terms. No model, raw logit arrays or training text are included. The official JMLR style is an external dependency, excluded from this distribution. The current PDF embeds subsets of [Latin Modern](https://ctan.org/pkg/lm) and [Computer Modern](https://ctan.org/pkg/cm). The archived v1.3 PDF embeds subsets of Libertinus Serif, New Computer Modern Math Book and DejaVu Sans Mono. Their original notices and licenses appear in the [Typst asset notices](https://github.com/typst/typst-assets/blob/main/NOTICE). AI assistance contributed to research, code, formalization and writing. No external validation is implied.
