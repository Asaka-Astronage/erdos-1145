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
The question of finding a single pair that works for every exponent is open
within this work. Claude coordinated the research and verification, and
Codex produced the formalization. The original verification compiled all 26
modules from scratch and replayed them in the kernel. The final theorem
depends on `propext`, `Classical.choice`, and `Quot.sound`.

With Elan installed, run `lake update`, `lake exe cache get`, and
`sh check.sh` in this directory. The Lean and Mathlib versions are pinned.
