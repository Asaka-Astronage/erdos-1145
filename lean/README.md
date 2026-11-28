# A Lean counterexample to the two-set Erdős–Sárközy question

`Erdos1145.not_erdos1145Prop` proves the negation of the eventual-coverage statement in Formal Conjectures. The proof uses a concrete pair of infinite sets of positive integers. Their increasing enumerations have ratio tending to one. Their sumset contains every sufficiently large integer. For every natural number, the number of ordered representations is strictly below the same explicit constant.

| Claim | Lean declaration | File |
|---|---|---|
| Concrete sets, parameters and admissible tags | `Construction.A`, `Construction.B` | [Construction.lean](Construction.lean) |
| Infinitude and canonical enumeration ratio | `Construction.rank_ratio` | [RankLimit.lean](RankLimit.lean) |
| Eventual coverage from twice the target being at least five times the first block start | `Construction.eventual_coverage` | [Cofinite.lean](Cofinite.lean) |
| Exact ordered representation function | `Construction.pairs`, `Construction.mem_pairs` | [Representations.lean](Representations.lean) |
| Global nearby count, including exceptional jumps | `Construction.near_count` | [NearbyTotal.lean](NearbyTotal.lean) |
| Global distant count | `Construction.Far.far_count` | [FarTotal.lean](FarTotal.lean) |
| Strict upper bound of 10⁷ C² and existence theorem | `Construction.representation_bound`, `Construction.erdos_sarkozy_counterexample` | [GlobalProof.lean](GlobalProof.lean) |
| Indicator convolution equals the cardinality of the ordered pairs, and the conjecture is false | `Erdos1145.convolution_count`, `Erdos1145.not_erdos1145Prop` | [FormalStatement.lean](FormalStatement.lean) |

All `Construction` names in the table are inside `Erdos1145`. The constant is C = 80000 · 4⁴⁸. The admissibility arguments and the estimates apply to arbitrary indices and targets.

## Reproduction

Use Elan and the toolchain in `lean-toolchain`. From this directory run the following commands. The cache command downloads precompiled mathlib dependencies.

```sh
lake exe cache get
python3 verify.py --independent
```

The script builds the package, checks the axiom reports for nine declarations, exports the proof closure of the three terminal theorems, and checks it with `lean4lean`. Running `python3 verify.py` performs the build and axiom checks alone. The manifest pins mathlib to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` with Lean v4.37.0-rc1.

The statement adapter reproduces the upstream definitions of the indicator, convolution and conjecture in this toolchain. Their defining text was compared against the cited upstream commit. The project builds independently of the upstream conjecture declaration. The formal result concerns eventual coverage and the two-set question. Human mathematical review and priority are separate from this proof check. [Pinned upstream problem](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/1145.lean)

[Verification record](VERIFICATION.txt)
