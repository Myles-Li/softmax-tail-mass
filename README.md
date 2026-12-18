# Softmax tail mass at variable temperature

A teacher scores a training prefix once. One student uses the scores as they are. Another wants a softer distribution. The same twenty tokens stay on top, but the probability of **everything else** can change sharply. How much extra information lets both students reuse the same cache?

**Four sampled sums suffice. Three fail even with exact readings.** Each sum combines the remaining tokens at one temperature. This sample count applies to 100,000 tokens, exact relative logits for the top 20, and fixed global sampling points including both endpoints of the temperature interval [1, 2]. The goal is an absolute error of at most one percentage point for every row and every temperature. [EULLM already stores multiple normalizers](https://github.com/eullm/eullm/pull/427) for a fixed menu. We cover the entire interval and rule out every placement of the third sample under these assumptions.

- **Lower bound.** [Two finite rows](Collision.lean) can give identical readings at all three chosen temperatures while differing elsewhere by more than 2.8 percentage points. Even a nonlinear decoder must miss one answer by over 1.4 points.
- **Upper bound.** The [decoder](cache.py) and [table](weights.txt) limit error to 0.876 percentage points with four rounded sums, allowing for quantization in exact arithmetic. The original square-root codes take 8 bytes per row. A second logarithmic format uses **5 bytes for the tail alone**. Both exclude the head, IDs, indexing and alignment. Optimal bit cost remains open.
- **Evidence.** [Paper](paper.pdf) · [Typst source](paper.typ) · [Lean scope](#lean-scope) · [Independent arithmetic](crosscheck.py). The 10-page paper remains at v1.0. The v1.1 experiment supplement is separate.

## What happened in student training?

The [v1.1 experiments](experiments/README.md) include **both** a failed pilot and a follow-up with different openings. We trained only a copy of the TinyStories-1M output projection against a TinyStories-28M teacher. The pilot reduced agreement with the teacher's first choice from 58.33% to 52.17% even with exact 21-class targets.

Here the 21 classes are the teacher’s twenty leading tokens and a single “other” category. In the follow-up, the 5-byte method and those exact targets led to the same first choice at every paired test position, across all three training seeds. Simple log-cubic interpolation did too. Agreement with the teacher averaged 60.00%, compared with 59.58% before training. The gap between the teacher’s and student’s full distributions (KL, lower is better) at temperature 1 rose slightly for the compressed targets, though it fell on average at the three training temperatures. The 480 test positions came from just **eight openings**. This provides no reliable evidence of a quality or speed gain.

On [16 GPT-2 positions at 129 queries](experiments/README.md#gpt-2-cache-replay), the maximum tail error was 0.152 percentage points for the 5-byte table versus 0.224 for interpolation with the same fields. At 8 bytes, interpolation had the smaller observed maximum. It can still miss by over 1.6 points on a [two-level input](crosscheck.py). Use the table when the all-input bound matters. A single preplanned temperature needs only one field.

## Minimal reproduction

Use Python 3.11 or later with assertions enabled. Run from this directory. These commands are offline and require only the standard library.

```sh
python -B verify.py
python -B crosscheck.py
python -B menus.py
python -B cache.py
python -B intervals.py
python -B audit.py
python -B replay.py
python -B experiments/report.py
```

Expect 952 and 6 prefix-test cells, 386 and 4 Bernstein cells, three menu collisions, two byte lengths, passing interval and boundary checks, and reports on 46 stress rows and 128 synthetic rows. The two arithmetic checkers use separate polynomial formation and positivity tests. Neither needs a solver. See [v1.0 sample output](results.txt). The last command separately audits the [saved v1.1 measurements](experiments/measurements.json), including validation choices and prompt-level statistics. For independent GPT-2 checks and optional GPU replay see [reproduction instructions](experiments/README.md#reproduction). SHA256SUMS lists the other files. On Unix run `sha256sum -c SHA256SUMS` with unmodified line endings.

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

Use [intervals.py](intervals.py) to audit rational inputs, with nonnegative tail gaps measured **below** the twentieth score. It returns a code only when interval endpoints agree and raises on unresolved boundaries. `certified_read` uses rational arithmetic and a probability enclosure. It raises if the width exceeds 0.000001. The theoretical format rounds exact half steps upward. Binary64, approximate sums, reordered tokens and rounded head logits need their own error accounting.

## Replay details

[replay.py](replay.py) compares four-field interpolation, alternative quantization, a preplanned query and the two table formats. All reported scalar errors are in **percentage points**. The fixed1 diagnostic reuses a T=1 probability for other queries. Its error measures the cost of changing a target while ignoring the change. A genuinely fixed-temperature task has no such mismatch. The planned oracle stores one sum at the requested temperature, with advance knowledge for each test. Worst examples are indexed from zero. Stress row 45 is the rational log-cubic counterexample.

Optional online checks use a small HTTP range from the public [llm.c starter pack](https://huggingface.co/datasets/karpathy/llmc-starter-pack/tree/3f334304c1d7897581792d5e982ed7f86b69f468). Each reads 3,219,520 bytes in memory and refuses a full response. The header, length and SHA-256 are checked. See [write_state](https://github.com/karpathy/llm.c/blob/master/train_gpt2.py) for the layout. The first 16 positions from one debug batch have 50,257 logits each. These are correlated checks, not an independent corpus study. The first replay used 65 queries. The final run includes 64 additional midpoints. Two worst table cases are also audited with integer enclosures.

```sh
python -B replay.py --real
python -B audit.py --real
```

No data download is needed to verify the theorem. The [optional design script](design.py) reproduces the search with NumPy 2.3.2 and SciPy 1.16.2 (CPython 3.13.7). Run `python -B design.py` to print candidates. Solver changes can alter coefficients. Always verify any replacement table with both checkers. Neither the search nor the training positions are an input to the proof once the table is fixed.

## Lean scope

> *I need someone to Lean on*

[Bounds.lean](Bounds.lean) proves the error bound assuming `Tail.tableOK`. The next step is to prove this condition in Lean for the 65 rows that the two independent programs check below.

In an existing built Mathlib checkout at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with Lean 4.36.0, use the following commands with the source paths resolved relative to your checkout. No project-specific Lean modules are required.

```sh
lake env lean -j1 /path/to/Collision.lean
lake env lean -j1 /path/to/Bounds.lean
```

Equivalently export the checkout's built LEAN_PATH, and run `lean -j1 Collision.lean` followed by `lean -j1 Bounds.lean`. The local check passes the same bytes via standard input. The files include `#print axioms`. See [the local transcript](lean-results.txt). The main declarations use propext, Classical.choice and Quot.sound.

- [Collision.lean](Collision.lean) proves Tail.exact_obstruction and Tail.rounded_obstruction for every interior location and decoder, including the common unit head in P and 99,980 finite nonpositive logits. Sorting and assigning the observable IDs is described in the paper. Tail.menu checks integer identities for the separate 1,2,4 temperature menu.
- [Bounds.lean](Bounds.lean) proves Tail.continuous assuming Tail.tableOK. Specialize to exponents (64,80,112,128) and the 65 rational rows. Tail.upper also accepts other restorations with the stated noise bound. Tail.chord_poly, Tail.quant, Tail.capacity, Tail.tv and Tail.positive_poly check important ingredients.
- The **concrete tableOK instantiation** is verified externally by [verify.py](verify.py) and [crosscheck.py](crosscheck.py). Polynomial expansion and subdivision are outside Lean. Compact encoding uses a separate exact integer power check plus the ratio argument in the paper. Programs, machine rounding and replay are not formally verified.

## Rebuild the paper

With Python package typst 0.15.2 (the embedded PDF creator reports 0.15.1), from this directory run

```sh
python -B -c "import typst; typst.compile('paper.typ',output='rebuilt.pdf',ignore_system_fonts=True,timestamp=1797519600)"
```

## License and attribution

The original Python and Lean sources, runnable snippets, and coefficient table are covered by [MIT](LICENSE-MIT). Preserve the notice and license when distributing copies or substantial portions. The original paper text, typesetting source and rendered paper, both READMEs and output descriptions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the [paper at v1.0](https://github.com/Myles-Li/softmax-tail-mass/tree/v1.0) or [experimental supplement at v1.1](https://github.com/Myles-Li/softmax-tail-mass/tree/v1.1) by title, version and source URL. Retain notices and indicate changes. See also [prompt attribution and external inputs](experiments/README.md#sources-and-scope-of-reuse). Checksums and numerical facts identify the version. Third-party publications, fonts, dependencies, data and linked projects remain subject to their own terms. No model, raw logit arrays, training text or third-party source code is included. The PDF embeds subsets of Libertinus Serif, New Computer Modern Math Book and DejaVu Sans Mono. Their original notices and licenses appear in the [Typst asset notices](https://github.com/typst/typst-assets/blob/main/NOTICE). AI assistance contributed to research, code, formalization and writing. No external validation is implied.
