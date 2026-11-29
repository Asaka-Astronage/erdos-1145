# Erdős–Sárközy #1145 · 2026-11-28 revision

[English manuscript](../SOLUTION_1145_REVISED.md) · [Lean theorem counting nearby representations](NearbyCount.lean) · [Verification script](check.py)

The manuscript gives a proposed counterexample to the two-set problem. The accompanying Lean development proves the multiplicity estimate for nearby blocks in their digit coordinates, together with lemmas for the distant blocks and the coverage argument. The theorem asserting the existence of the two infinite sets with all three properties is still to be formalized.

## Verification scope

| Manuscript | Result checked in Lean | Scope of the result |
|---|---|---|
| §3, interval lemma | `CoverageInterval.consecutive_solutions` | For arbitrary positive coprime strides and the indicated endpoint bounds, the integer target has a run of consecutive solutions within the box. |
| §1, §§3.5–3.6 | `TagDensity.coverLength`, `admissible_of_outside`, `retainedTrial` | A list of length 816·3ᴷ covers all rejected residues. With the actual masks and constants, four rows of the stride table have a common admissible trial among the first 40·4⁴⁸. This theorem takes the row, width, signs and starting numerator for each test. |
| §3.5, drift estimate | `CoverageSlopes.slope_error`, `six_is_too_small` | Across both step directions and all sign choices the error is at most 16/m. The plus test on the smaller block in the adjacent nonjump case exceeds 6/m. |
| §§4.3–5.4 | `Bridge.oppositeLowUnique`, `FarTag.detectedIndexCount` | Complementary bottom words are recovered uniquely. In the range where the tag is visible in the larger block's low digits, the highest marked digit leaves at most 61 indices for the chosen cutoff 60. |
| §5.6 | `FarFold.parity_of_word`, `plus_stride_unique`, `minus_stride_unique_with_flag` | For odd width, a residue in one aligned block gives at most one word modulo the plus stride and at most two modulo the minus stride. |
| §§6.1–6.2 | `Bridge.fromDigitBlocks`, `Bridge.occurringLengthCount`, `NearbyCount.nearbyRepresentationCount` | Both digit words and both summand parameters appear in the sum. Fixing the target, larger-block data, orientation and ratio leaves at most 168 lengths, including the short-length and small-quotient exceptions. The corresponding number of distinct representations is at most 168·(100C+1)·3·4C. |

All theorem names in the table have the leading namespace `Erdos1145`. In §6 of the English text, the offset Δ, carry κ and low remainder λ correspond to the offset B, prefix carry and remainder l in the Lean files.

The bound of 168 is per fixed ratio Z and orientation. The exceptional adjacent jump with the smaller summand having the longer low word is counted separately in manuscript §4.2. In the formalization, the larger parameter ranges over all integers, which includes all retained choices from the manuscript. Section 6's Lean bound is slightly tighter than the estimates used in the manuscript's final arithmetic.

## Remaining steps for a formal proof of #1145

1. Define the full indexed sets, increasing enumerations, and representation function. Derive the scale and digit hypotheses used here from membership in those sets. Prove equal block sizes, infinitude and the ratio limit.
2. Translate each target sum in the same-block and adjacent-block intervals into the coprime-stride rectangle, verify its endpoint margins, and identify the four tags of the resulting progression with the four row formulas. Join the covered intervals to obtain cofinite coverage.
3. Complete the exceptional and distant-block counts, combine the index choices with the nearby-block bound, and state the uniform bound for the global representation function. The manuscript gives these arguments and separately proves the finite modification covering all nonnegative integers.

## Reproduce the checks

From this directory, run the following with Python 3 and Lean 4 on the path.

```sh
python3 check.py
python3 ../verify1145.py
```

To select a particular Lean installation, use `python3 check.py --lean /path/to/lean`. The script builds eleven modules using Lean's bundled standard library in a temporary directory and checks the axiom dependencies of all 56 exported theorems. Both Lean 4.36.0 and 4.37.0-rc1 passed with warnings treated as errors. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The second command runs the original finite test suite with its fixed random seed. It includes 24 folding cases, 14 explicit sums checked by membership in the literal construction, signed carries, quotient identities, tag estimates and paired ordering.

To replay the compiled declarations in the Lean kernel, add `--checker /path/to/matching/leanchecker` to the first command. Add `--independent` to run the bundled exporter and check the exported theorem dependencies with lean4lean. The [audit report](AUDIT.md) records the source comparison and the scope of the reproduction.

## Fixed-start finite computations

Two finite rank-gap calculations include explicit witnesses and reproducible search programs. [Fixed-start bounds at width one](FIXED-START-WIDTH-ONE.md)
