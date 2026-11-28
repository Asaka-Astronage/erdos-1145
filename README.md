# A candidate counterexample to Erdős Problem 1145

This manuscript constructs two infinite sets of positive integers A and B. The ratio of their kth elements tends to 1, their sumset contains every sufficiently large integer, and the number of ordered representations as a sum from A and B is uniformly bounded.

- [Revised proof manuscript in Japanese](SOLUTION_1145.md)
- [Python checks for selected instances and arithmetic identities](verify1145.py)
- [Four auxiliary Lean lemmas](verify1145.lean)

The manuscript gives the argument for the infinite construction. The Python checks cover finite instances, and Lean checks four auxiliary arithmetic lemmas. The full proof awaits external review. AI tools assisted with the construction, manuscript, and review.

Run the checks with `python3 -I -B verify1145.py` and `lean verify1145.lean`.

[Problem statement](https://www.erdosproblems.com/1145)
