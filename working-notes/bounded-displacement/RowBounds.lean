import Mathlib

namespace BoundedGapRoundThree

/-- The square identity for a matrix of coherent pair counts in a convolution ring. -/
theorem typed_square {R : Type*} [CommSemiring R] (x y : R) :
    (2 * x * y)^2 = 4 * x^2 * y^2 := by ring

/-- A covered even row with upper level four has variance at most one. -/
theorem even_variance {μ V : ℝ} (h : V ≤ (4-μ)*(μ-2)) : V ≤ 1 := by
  nlinarith [sq_nonneg (μ-3)]

/-- A covered row of levels one or two has variance at most one quarter. -/
theorem mixed_variance {μ V : ℝ} (h : V ≤ (2-μ)*(μ-1)) : V ≤ 1/4 := by
  nlinarith [sq_nonneg (μ-3/2)]

theorem two_rows_incompatible {s c vs vc : ℝ}
    (hs : 2 ≤ s) (hc : 1 ≤ c)
    (hsvar : vs ≤ (4-s)*(s-2)) (hcvar : vc ≤ (2-c)*(c-1))
    (hjoint : s + 2*c ≤ vs + 4*vc) : False := by
  linarith [even_variance hsvar, mixed_variance hcvar]

theorem forced_equal_weights {a b x y : ℝ}
    (hA : a ≤ x) (hB : b ≤ y)
    (hx : x ≤ 1) (hy : y ≤ 1) (hs : 2 ≤ a+b) : a=1 ∧ b=1 := by
  constructor <;> linarith

/-- The level-one estimate for the entire family of width-two dimers. -/
theorem singleton_bound {μ V p₁ p₃ : ℝ}
    (hV : 4*μ/7 ≤ V) (hp : V+μ^2-6*μ+8=3*p₁-p₃) :
    31/49 ≤ 3*p₁-p₃ := by
  nlinarith [sq_nonneg (μ-19/7)]

/-- The two absolute-value squares used in the joint minor-arc bound. -/
theorem phase_bound (x y u v : ℝ) :
  (x^2+y^2+u^2+v^2)^2 ≤
  ((x^2-y^2)+(u^2-v^2))^2 + (2*x*y+2*u*v)^2 +
  4*((x*u-y*v)^2+(x*v+y*u)^2) := by
  nlinarith [sq_nonneg (x*u+y*v),
    show ((x^2-y^2)+(u^2-v^2))^2 + (2*x*y+2*u*v)^2 +
      4*((x*u-y*v)^2+(x*v+y*u)^2) -
      (x^2+y^2+u^2+v^2)^2 = 4*(x*u+y*v)^2 by ring]

#print axioms typed_square
#print axioms two_rows_incompatible
#print axioms forced_equal_weights
#print axioms singleton_bound
#print axioms phase_bound
end BoundedGapRoundThree

namespace BoundedGapRoundThree

-- Translating all A origins by a common value sets the first residue to zero.
-- Add one to every B displacement so all arithmetic uses Nat.
def singletonRowsPass (q x y : Nat) : Bool := Id.run do
  let aa := [0,x,y]
  let bb := [0,x+1,y+2]
  let rows := aa.flatMap fun a => bb.map fun b => (a+b)%q
  let diagonal := [0,(2*x+1)%q,(2*y+2)%q]
  return (List.range q).any fun i =>
    rows.count i == 0 || (rows.count i == 1 && diagonal.contains i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem checked_ordinary_residues :
    [6,7,8,9].all (fun q => (List.range q).all (fun x =>
      (List.range q).all (fun y => singletonRowsPass q x y))) = true := by
  decide

theorem six_two_impossible {s c vs vc : ℝ}
    (hS : vs ≤ (6-s)*(s-2)) (hC : vc ≤ (2-c)*(c-1))
    (hjoint : s+2*c ≤ vs+4*vc) : False := by
  nlinarith [sq_nonneg (s-7/2), sq_nonneg (c-5/4)]

theorem four_three_impossible {s c vs vc : ℝ}
    (hS : vs ≤ (4-s)*(s-2)) (hC : vc ≤ (3-c)*(c-1))
    (hjoint : s+2*c ≤ vs+4*vc) : False := by
  nlinarith [sq_nonneg (s-5/2), sq_nonneg (c-7/4)]

#print axioms checked_ordinary_residues
#print axioms six_two_impossible
#print axioms four_three_impossible
end BoundedGapRoundThree
