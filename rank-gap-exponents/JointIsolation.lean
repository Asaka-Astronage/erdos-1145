import Mathlib

namespace JointIsolation

/-- The surplus left after subtracting the finite occupation bound from the
    Fourier lower bound. Coordinates are the four proportions of origins. -/
def quad (a b c d : ℝ) : ℝ :=
  360*(a^2+b^2+c^2+d^2) + 64*(a*b+c*d) - 4*(a*c+b*d) - 600*(a*d+b*c)

theorem positive_gap (a b c d : ℝ) (hs : a+b+c+d=1) : (45:ℝ)/2 ≤ quad a b c d := by
  have decomp : 4*quad a b c d = 90*(a+b+c+d)^2 + 694*(a+b-c-d)^2 +
      626*(a-b+c-d)^2 + 30*(a-b-c+d)^2 := by unfold quad; ring
  rw [hs] at decomp
  nlinarith [sq_nonneg (a+b-c-d), sq_nonneg (a-b+c-d), sq_nonneg (a-b-c+d)]

theorem incompatible {μ V s : ℝ} (hμ : 0 < μ) (hV : μ*s ≤ V)
    (hi : V+(μ-12/5)^2 ≤ μ*(s-9/400)) : False := by
  nlinarith [sq_nonneg (μ-12/5)]

#print axioms positive_gap
#print axioms incompatible
end JointIsolation
