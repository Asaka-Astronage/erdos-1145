# Audit of the #1145 candidate counterexample

The English verification manuscript, the original Japanese proof and a separately prepared English draft agree on the construction and the three conclusions. This review found one incorrect estimate in an earlier review note. The manuscripts use a valid bound at that step. No discrepancy affecting the claimed theorem was found. A formal proof of the global existence statement remains open in this repository.

## Comparison of the proofs

| Part | Check and finding |
|---|---|
| Definition and quantifiers | The sets use positive integers, the enumerations are in increasing order, and each ordered pair has its first coordinate in A. The proposed uniform bound is for every target. Requiring coverage only for sufficiently large integers agrees with the target proposition in Formal Conjectures. |
| Construction and ranks, §§1–2 | Both sets retain the same parameter after both tag checks. Each such parameter contributes exactly 2ᵉ terms on each side. The unsubtracted starting coefficient and the half-open block boundaries preserve the ordering, yielding a relative error at most 4/m + 1/(Cm²). |
| Coverage, §3 | The equal-block interval is [2.5, 5.5] and the adjacent interval is [5.25, 10.5], in units of C·4ⁱ. The next equal-block interval starts at 10 in those units. At a jump, P is divided by four and the new width parameter is multiplied by four. Both candidate stride pairs are coprime because an odd power of two is 2 or 3 modulo 5. |
| Four tag checks, §§3.5–3.6 | Four possible floor breakpoints leave a run of at least 2L* among 10L* consecutive points. The manuscript then takes exactly L* points, on which each affine test visits a residue at most four times. The Lean proof selects a subinterval of length L*/4 on which each slope is injective. Both counts give a survivor at the stated density. |
| Distant blocks, §§4–5 | The exceptional adjacent jump with eᵢ > eⱼ is counted first. In the tag-detection case the smaller term is below Pⱼ/4 and the larger low word is at most 2(Pⱼ−1)/3. Their sum is below Pⱼ, as required to read its highest bit. Folding an odd number of bits exchanges the permitted parities. The two endpoints explain the multiplicity of two for the minus stride. |
| Nearby blocks, §6 | Re-expanding the small coefficient gives the signed carry in {−1,0,1}. Substituting the quotient and remainder of ρ in equation (1) gives the signed displacement in (2) and the error in (3), including the sign of the k term. The prefix comparison fixes the target, the larger block, the orientation and Z. Both compared lengths satisfy D ≥ 100C. Short lengths and small D are counted separately. The Lean bound of 168 lengths for each fixed Z is inside the manuscript's estimate of 170. |
| Global bound and conventions, §7 | For C ≥ 10 the displayed bound sums to at most 2,455,504·C², below 10⁷·C². In the English manuscript, filling both initial segments up to a block boundary adds equal numbers of elements, preserving the eventual comparison at the same rank. The independent draft instead equalizes the finite additions explicitly. Both arguments give coverage of all nonnegative integers. Translation of both sets yields all integers from 2 with strictly positive summands. |

## Corrected estimate and new formal check

An earlier review used 6/m as the maximum deviation of a tag slope from an integer. For the smaller block's plus test in a constant-width adjacent pair the parameter step is 4(m+1), so the actual slope is 4(m+1)²/m². Its deviation from 4 equals 8/m+4/m². The English and Japanese manuscripts use 16/m. The new slope proof checks every row and both directions after clearing positive denominators. [CoverageSlopes.lean](CoverageSlopes.lean)

The new density proof covers each difference word by a signed word with three choices per digit. For each shifted residue test it enumerates possible preimages using the quotient and the residue of the scaled floor. The resulting list has length 816·3ᴷ and contains every rejected tag residue. Repetitions and extra candidates only enlarge the list. With the actual K = 48 and C = 80000·4⁴⁸, the density and drift estimates imply that four tests from the stride table have a common admissible trial. [TagDensity.lean](TagDensity.lean)

The new theorem starts with four rows and initial numerators. Its conclusion certifies the filtering step. A complete coverage theorem still has to derive the parameter progressions from an arbitrary target integer, check the endpoint margins in its block, and use the surviving parameter pair to build a representation.

## Reproduction and remaining scope

The archived nine-module revision rebuilt from source under Lean 4.36.0 and 4.37.0-rc1. Both builds passed the dependency audit for its 49 exported theorems. Its original Python checks passed for the 24 folding cases, 14 explicit sums and the signed-carry, quotient, tag and rank checks.

The eleven-module edition includes seven additional exported theorems. All 56 passed the axiom audit on both toolchains, with warnings treated as errors. Each matching leanchecker also replayed the declarations of all eleven compiled modules. The dependency closure of all 56 theorem statements and proofs was also exported and checked by the separate lean4lean implementation. It accepted 4,471 declarations for Lean 4.36.0 and 4,934 for 4.37.0-rc1. These counts include library dependencies. The dependency audit permits only propext, Classical.choice and Quot.sound. These results apply to the listed Lean statements. The rank limit, cofinite coverage, remaining distant and exceptional counts and assembly into the final existence theorem still require formalization. [Reproduction commands and theorem map](README.md)
