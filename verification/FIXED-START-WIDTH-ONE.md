# Finite computations for two sets at rank width one

Let \(A=(a_i)\) and \(B=(b_i)\) be strictly increasing lists of positive integers of the same finite length. The constraint is \(|a_i-b_i|\le1\) for each rank. Count ordered cross representations \((a,b)\in A\times B\) and impose the cap on every sum, including sums outside the displayed coverage interval.

| Global cap | Coverage starts at | Result |
|---|---:|---|
| 3 | 6 | Exact maximum endpoint **242**. A 24-rank witness covers 6 through 242. Two exhaustive searches rule out coverage through 243. |
| 4 | 2 | A 41-rank witness covers **2 through 561**. This is an attained endpoint. |

The first witness has 74, 94 and 69 sums with one, two and three representations in its coverage interval. The second has 140, 162, 139 and 119 sums with one through four representations. [Cap 3 witness](width-1-start-6.json) · [Cap 4 witness](width-1-start-2.json)

The witnesses store each coordinate minus 1 and both sum endpoints minus 2. To verify the coverage and the global cap, run:

```sh
python3 -B check_witness.py width-1-start-6.json width-1-start-2.json
```

## Upper bound for cap 3 and start 6

For the target 243, trim any candidate immediately after the last rank that has at least one coordinate at most 242. Any pair representing a number at most 243 uses coordinates at most 242. The partner at the last retained rank is at most 243 by the width bound. Trimming preserves the rank constraint, the required representations, and the global cap. Thus the search needs only coordinates up to 242 after normalization, with required sums 4 through 241. The same truncation applies to prefixes of infinite pairs with these fixed parameters.

The rank search chooses the next pair of increasing coordinates. The independent coordinate search chooses at each integer whether to place it in either list, both or neither. It checks the global cap and keeps only states whose unfinished ranks can still be matched. Run the two programs from this directory with a C++17 compiler:

```sh
c++ -O3 -std=c++17 rank_search.cpp -o /tmp/e1145-rank
c++ -O3 -std=c++17 gap_coordinates.cpp -o /tmp/e1145-coordinates
/tmp/e1145-rank 3 1 4 450 3600
/tmp/e1145-coordinates 3 1 4 241 3600
```

The recorded rank search output had `status=EXHAUSTED`, `best=240` and `nodes=2286265595`. The coordinate search had `status=UNSAT`, `target=241` and `nodes=12167987954`. The final argument is the run budget in seconds. Increase it if a replay reports `TIMEOUT`. Both runs use one thread.

Codex produced the witnesses and the two enumerators. A separate AI review recounted the cap-3 witness and checked the scope of the upper bound. The upper bound is a reproducible exhaustive computation. The experiments address these fixed widths, caps and starts. The repository's infinite construction and historical attribution are described separately. [Repository overview and prior work](../README.md)
