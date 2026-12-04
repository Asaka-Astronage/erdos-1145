# Bilinear variance and rank-displacement certificates

For eventually bounded mixed representation counts, a logarithmic variance bound $V_T/M_T^2\ge1+(60+40\Lambda_T)^{-1}-o(1)$ holds along subsequences with $M_T^2$ bounded away from zero. Its finite shifts use actual intersections $A\cap(B-e)$. [Variance theorem and corrected constants](variance.md)

For the concentration bounds, enumerate the two sets increasingly and use **matching ranks**: $A_e=\{a_i:b_i-a_i=e\}$. Assume bounded rank displacement and that every sufficiently large integer is a mixed sum. If the eventual cap is five then $\limsup S_{2,T}^{\rm rank}<0.829635$. If $\limsup S_{2,T}^{\rm rank}>0.998736$ then the limsup representation count is at least eight. The previous definition using all shifted intersections in these two corollaries is withdrawn. The two notions can differ even for three-element sets. Under the indicated convergence assumptions the cap-five result compares with the previous 0.835786 bound. A separate single-shift reduction from Hesse gives a stronger cap-seven comparison near 0.998178. [Derivation and counterexample](derivation.md) · [Earlier rank bound](../bounded-displacement/PROOF_K.md) · [Erdős 1145](https://www.erdosproblems.com/1145)

Internal ChatGPT mathematical review accepted the variance theorem with the repaired optimization and the two corollaries for the rank statistic. All five finite certificates were checked by exact rational elimination using the published polynomial coefficients. The check uses no numerical optimizer. It shares its coefficient-generation formulas with the solver. No individual A/B/C rating, Lean proof or general solution of problem 1145 is claimed. [Exact certificate data](bilinear_certs.json) · [Checker](verify_k7_exact.py) · [Output](verify_k7_exact-results.txt)

From this directory run `python3 -B verify_k7_exact.py`.

[Exact quadratic coefficient check and three-point counterexample](verify_constants.py) · [Output](verify_constants-results.txt)
