# Arbitrarily small power exponents for rank gaps

For each real exponent $\varepsilon>0$, there exist infinite sets $A,B$ of
positive integers such that $A+B$ is cofinite, the number of ordered
representations of every integer as $a+b$ is bounded by one constant, and
the increasing enumerations satisfy $|a_m-b_m|=O(a_m^{\varepsilon})$.
The sets and the bound may depend on $\varepsilon$.

The formal theorem is [`BoundedRank.epsilon_main`](Main.lean), whose statement
is in [`StatementEps.lean`](StatementEps.lean). This is a refinement in the
two-set setting of [Erdős Problem 1145](https://www.erdosproblems.com/1145).
Howe, Huffman, Kohlmeyer, and Kruer previously answered that problem in the
negative using a rank gap bounded by $5\sqrt{b_m}$. [Their theorem and repository](https://github.com/Ghuffy1/erdos-1145)

The formalization covers one pair of sets for each fixed positive exponent.
The question of finding a single pair that works for every exponent and has
a uniform representation bound remains open within this work. Claude coordinated the research and verification, and
Codex produced the formalization. The original verification compiled all 26
modules from scratch and replayed them in the kernel. The final theorem
depends on `propext`, `Classical.choice`, and `Quot.sound`.

With Elan installed, run `lake update`, `lake exe cache get`, and
`sh check.sh` in this directory. The Lean and Mathlib versions are pinned.


## Working proofs for quantitative refinements

- **Fixed precision.** For sufficiently small fixed $\varepsilon>0$, the draft gives a pair with rank gap $O_\varepsilon(a_m^\varepsilon)$ and a uniform representation bound $K$ satisfying $\log K=O(\varepsilon^{-1}\log(1/\varepsilon))$. The constructed family also has matching upper and lower orders in its own precision parameter. [Written proof](FIXED-PRECISION.md)
- **Variable precision.** Given any $F(n)\to\infty$, the draft gives a single pair with cofinite sumset, rank gap $|a_m-b_m|\le\min(a_m,b_m)^{o(1)}$, and eventual $r_{A,B}(n)\le F(n)$. The actual representation function of this construction is unbounded. [Written proof](VARIABLE-PRECISION.md)

Both drafts were developed with Codex and reviewed with ChatGPT. They use the same [finite basis and point selection](POINT-SELECTION.md). Lean verification applies to the fixed-exponent existence theorem above. The quantitative refinements are written proofs with AI review. For the fixed-precision calculation, run `python3 -B check_schedule.py` and compare the output with [the rational certificate table](schedule_bounds.csv). The table covers selected values of the precision parameter. External mathematical review is pending.

The starting point is the earlier counterexample of Howe, Huffman, Kohlmeyer, and Kruer, with the rank gap bounded by $5\sqrt{b_m}$. Plasma AI's related path-shell construction is discussed in the repository's prior-work notes. [Howe et al.](https://hexagonmath.org/2611.00758v1) · [Plasma AI](https://github.com/plasma-ai/erdos/blob/main/wiki/research/erdos_1145/monotone_path_shells.md)


## A necessary condition at rank gap one

If a cofinite pair has rank gap at most one and at most four ordered representations at each sum, a positive lower density of sums must have four representations entirely from four ranks whose entries are isolated in both sets. No representation of either adjacent sum uses those ranks. The finite inequality has been checked in Lean. [Written proof and reproduction](JOINT-ISOLATION.md)
