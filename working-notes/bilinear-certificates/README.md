# Rational certificates for a bilinear moment relaxation

The checker reconstructs the even and odd polynomial blocks for the five certificates, verifies symmetry and the vanishing top-degree term, and checks the positive-semidefinite inequalities by exact rational elimination. The resulting cap-five coefficient is below 0.829635. At cap seven the verified coefficient is below 0.998736. Subject to the analytic transfer, this gives a sufficient perturbation threshold of 0.998736 for the asymptotic-basis model with bounded rank displacement. The concentration statistic is the sum of squared logarithmically averaged offset masses divided by the averaged representation mass. The hypotheses require the analytic moment inequalities for mixed sums. The finite certificates alone give no unconditional improvement for arbitrary additive bases. [Certificate data](bilinear_certs.json) · [Exact checker](verify_k7_exact.py) · [Output](verify_k7_exact-results.txt)

The rational check was rerun without an optimizer. The general analytic extension is an author draft pending independent mathematical review. Its proposed cap-five coefficient improves the earlier 0.835786 bound if the analytic transfer holds. No ChatGPT approval, Lean formalization or separate A/B/C grade is recorded for the extension. Hesse’s symmetric moment bound and the earlier rank-displacement inequalities are the comparison results. [Hesse](https://github.com/azxer-gif/erdos-turan-lower-bound-8) · [Erdős problem 1145](https://www.erdosproblems.com/1145)

~~~sh
python3 -B verify_k7_exact.py
~~~

[Analytic derivation and hypotheses](derivation.md) · [Earlier cap-five bound](../bounded-displacement/PROOF_K.md)
