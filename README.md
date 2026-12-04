# A candidate counterexample to Erdős Problem 1145

This manuscript constructs two infinite sets of positive integers A and B. The ratio of their kth elements tends to 1, their sumset contains every sufficiently large integer, and the number of ordered representations as a sum from A and B is uniformly bounded.

## Prior work

Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer previously gave a negative answer to Erdős Problem 1145. Their Theorem 1.1 gives a termwise gap of at most $5\sqrt{b_i}$, covers every integer from 16,384 onward, and bounds ordered representations by 47,005. The Lean proof in this repository formalizes an independent construction. [Howe et al., Theorem 1.1](https://hexagonmath.org/2611.00758v1) · [Their proof and Lean source](https://github.com/Ghuffy1/erdos-1145) · [Correction on X](https://x.com/rwAqfrCaAy59564/status/2126700123032096839)

Earlier work on the problem includes Plasma AI’s path-shell construction for balanced cofinite complements with a logarithmic bound on representations. [Public path-shell notes](https://github.com/plasma-ai/erdos/blob/main/wiki/research/erdos_1145/monotone_path_shells.md)

## Proof and verification

- [Full Lean proof, upstream statement and reproduction steps](lean/README.md)
- [English manuscript used for verification](SOLUTION_1145_REVISED.md)
- [Earlier Lean lemmas and verification scope](verification/README.md)
- [Audit of the manuscripts and the proof checks](verification/AUDIT.md)
- [Revised proof manuscript in Japanese](SOLUTION_1145.md)
- [Python checks for selected instances and arithmetic identities](verify1145.py)
- [Four auxiliary Lean lemmas](verify1145.lean)

The full Lean proof constructs the sets, checks their rank limit and eventual coverage, and proves a strict uniform bound on the number of ordered representations. It also proves the negation of the Formal Conjectures statement in its indicator-convolution notation. The manuscript awaits external review. AI tools assisted with the construction, manuscript and verification.

Run the full check with `cd lean && python3 verify.py --independent`. The historical checks can be reproduced with `python3 -I -B verify1145.py` and `python3 verification/check.py` from the repository root.

The [separate working draft on arbitrarily small square-root coefficients](RESEARCH-2026-11-28.md) states its verification status and its relation to the earlier result.

[Problem statement](https://www.erdosproblems.com/1145)

[Working manuscripts, proofs, certificates, prior work and verification status](WORKING-NOTES.md)

[Rational certificates for the matching-rank statistic at caps five and seven](working-notes/bilinear-certificates/README.md)

[Corrected matching-rank concentration bounds](working-notes/bilinear-certificates/README.md) · [Bilinear variance inequality for finite shifts](working-notes/bilinear-certificates/variance.md)
