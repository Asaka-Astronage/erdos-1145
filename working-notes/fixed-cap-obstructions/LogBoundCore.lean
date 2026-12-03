import Mathlib

/-! Finite product measures for the independent subtrees of the last three planes.
The row variables are normalized to [0,1]. No independence within a row is needed. -/
open scoped BigOperators

namespace LogBoundCore

set_option maxHeartbeats 700000

theorem secant_exp {t x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (t*x) ≤ 1 + (Real.exp t-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1-x by linarith) hx (show 1-x+x=1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm t x]
  linarith [show 1 - x + x * Real.exp t = 1 + (Real.exp t - 1) * x by ring]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Exponential moment over the entire product space of row menus. -/
theorem product_mgf (weight X : (i : ι) → Ω i → ℝ)
    (w0 : ∀ i a, 0 ≤ weight i a) (w1 : ∀ i, ∑ a, weight i a = 1)
    (x0 : ∀ i a, 0 ≤ X i a) (x1 : ∀ i a, X i a ≤ 1) (t : ℝ) :
    ∑ ω : (i : ι) → Ω i, (∏ i, weight i (ω i)) * Real.exp (t * ∑ i, X i (ω i))
      ≤ Real.exp ((Real.exp t-1) * ∑ i, ∑ a, weight i a * X i a) := by
  classical
  let μ (i : ι) := ∑ a, weight i a * X i a
  have row (i : ι) :
      (∑ a, weight i a * Real.exp (t * X i a)) ≤ Real.exp ((Real.exp t-1) * μ i) := by
    calc
      _ ≤ ∑ a, weight i a * (1 + (Real.exp t-1)*X i a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (secant_exp (x0 i a) (x1 i a)) (w0 i a)
      _ = 1 + (Real.exp t-1)* μ i := by
        dsimp [μ]
        calc
          _ = ∑ a, (weight i a + (Real.exp t-1) * (weight i a * X i a)) :=
            Finset.sum_congr rfl fun a _ ↦ by ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, w1 i]
      _ ≤ _ := by linarith [Real.add_one_le_exp ((Real.exp t-1)*μ i)]
  calc
    _ = ∑ ω : (i : ι) → Ω i, ∏ i, weight i (ω i) * Real.exp (t * X i (ω i)) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, weight i a * Real.exp (t * X i a) := (Fintype.prod_sum (fun (i : ι) (a : Ω i) ↦ weight i a * Real.exp (t * X i a))).symm
    _ ≤ ∏ i, Real.exp ((Real.exp t-1) * μ i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg
        fun a _ ↦ mul_nonneg (w0 i a) (Real.exp_nonneg _)) (fun i _ ↦ row i)
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

/-- Probability of an upper tail, with an explicit arbitrary Chernoff parameter. -/
theorem product_tail (weight X : (i : ι) → Ω i → ℝ)
    (w0 : ∀ i a, 0 ≤ weight i a) (w1 : ∀ i, ∑ a, weight i a = 1)
    (x0 : ∀ i a, 0 ≤ X i a) (x1 : ∀ i a, X i a ≤ 1) {t z : ℝ} (ht : 0 ≤ t) :
    (∑ ω : (i : ι) → Ω i, if z ≤ ∑ i, X i (ω i) then ∏ i, weight i (ω i) else 0)
      ≤ Real.exp ((Real.exp t-1) * (∑ i, ∑ a, weight i a * X i a) - t*z) := by
  classical
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul]
  apply le_trans _ (product_mgf weight X w0 w1 x0 x1 t)
  apply Finset.sum_le_sum
  intro ω _
  have hw : 0 ≤ ∏ i, weight i (ω i) := Finset.prod_nonneg fun i _ ↦ w0 i _
  split_ifs with hz
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht)) hw
  · exact (zero_mul _).le.trans (mul_nonneg hw (Real.exp_nonneg _))

/-- Collision second moment converted to a sum of squared fibre discrepancies. -/
theorem fiber_energy {α : Type*} [Fintype α] (m : α → ℝ) {w N : ℝ}
    (hN : (Fintype.card α : ℝ) = N) (hp : 0 < N) (hw : ∑ a, m a = w) :
    ∑ a, (m a-w/N)^2 = (∑ a, m a*(m a-1)) + w - w^2/N := by
  classical
  have term (a : α) :
      (m a-w/N)^2 = m a*(m a-1)+m a-(2*w/N)*m a+(w/N)^2 := by ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hw]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  field_simp
  ring

/-- A translated parabola intersects a nonconstant parametrized line at most twice. -/
theorem line_branch {K : Type*} [Field K] (Z : Finset K) (x y dx dy c shift : K)
    (hc : c ≠ 0) (dir : dx ≠ 0 ∨ dy ≠ 0)
    (onCurve : ∀ t ∈ Z, y + dy*t = c*(x+dx*t)^2 + shift) : Z.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp h
  have slope {u v : K} (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v) :
      dy = c*dx*(2*x + dx*(u+v)) := by
    have prod : (u-v) * (dy-c*dx*(2*x+dx*(u+v))) = 0 := by
      linear_combination onCurve u hu - onCurve v hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hne))
  have one := slope hu hv huv
  have two := slope hu hw huw
  rcases eq_or_ne dx 0 with hd|hd
  · exact (dir.resolve_left (by simp [hd])) (by simpa [hd] using one)
  · have bad : c * dx^2 * (v-w) = 0 := by linear_combination two - one
    exact (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hd)) (sub_ne_zero.mpr hvw)) bad

/-- The same bound for any finite number of branches along the first varying plane. -/
theorem line_branches {K : Type*} [Field K] (Z slopes : Finset K) (x y dx dy shift : K)
    (coef : ∀ c ∈ slopes, c ≠ 0) (dir : dx ≠ 0 ∨ dy ≠ 0)
    (hit : ∀ t ∈ Z, ∃ c ∈ slopes, y + dy*t = c*(x+dx*t)^2 + shift) :
    Z.card ≤ 2*slopes.card := by
  classical
  let row (c : K) := Z.filter (fun t ↦ y + dy*t = c*(x+dx*t)^2 + shift)
  have cover : Z ⊆ slopes.biUnion row := by
    intro t ht
    obtain ⟨c,hc,h⟩ := hit t ht
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨ht,h⟩⟩
  calc
    Z.card ≤ (slopes.biUnion row).card := Finset.card_le_card cover
    _ ≤ ∑ c ∈ slopes, (row c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ slopes, 2 := Finset.sum_le_sum fun c hc ↦
      line_branch (row c) x y dx dy c shift (coef c hc) dir
        (fun _t ht ↦ (Finset.mem_filter.mp ht).2)
    _ = _ := by simp [Nat.mul_comm]

/-- Discard later coordinates of an affine line after the first changing plane.
The functions shift may depend on all earlier planes of the actual point. -/
private def linePrefix {K : Type*} [Field K] {d : ℕ} (x y dx dy : Fin d → K)
    (i : Fin d) (t : K) (j : Fin i.val) : K × K :=
  let k : Fin d := ⟨j.val, lt_trans j.isLt i.isLt⟩
  (x k + dx k*t, y k + dy k*t)

theorem triangular_line_cap {K : Type*} [Field K] {d : ℕ}
    (Z slopes : Finset K) (x y dx dy : Fin d → K)
    (shift : (i : Fin d) → (Fin i.val → K × K) → K)
    (coef : ∀ c ∈ slopes, c ≠ 0) (changes : ∃ i, dx i ≠ 0 ∨ dy i ≠ 0)
    (hit : ∀ t ∈ Z, ∀ i, ∃ c ∈ slopes,
      y i + dy i*t = c*(x i+dx i*t)^2 + shift i (linePrefix x y dx dy i t)) :
    Z.card ≤ 2*slopes.card := by
  classical
  let moving := Finset.univ.filter (fun i ↦ dx i ≠ 0 ∨ dy i ≠ 0)
  have ne : moving.Nonempty := by
    obtain ⟨k,hk⟩ := changes
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let i := moving.min' ne
  have dir : dx i ≠ 0 ∨ dy i ≠ 0 := (Finset.mem_filter.mp (moving.min'_mem ne)).2
  have eqpref (t : K) : linePrefix x y dx dy i t = linePrefix x y dx dy i 0 := by
    funext j
    let k : Fin d := ⟨j.val,lt_trans j.isLt i.isLt⟩
    have hklt : k < i := j.isLt
    have hk : ¬(dx k ≠ 0 ∨ dy k ≠ 0) := by
      intro h
      have hk' : k ∈ moving := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact (not_le_of_gt hklt) (moving.min'_le k hk')
    push Not at hk
    change (x k+dx k*t,y k+dy k*t)=(x k+dx k*0,y k+dy k*0)
    simp [hk.1,hk.2]
  apply line_branches Z slopes (x i) (y i) (dx i) (dy i) (shift i (linePrefix x y dx dy i 0)) coef dir
  intro t ht
  simpa only [eqpref t] using hit t ht i

/-- The ordinary encoding of a coordinatewise sum and its digit overflows. -/
theorem digit_overflow {d : ℕ} (p : ℕ) (x y : Fin d → ℕ) :
    (∑ i, x i * p^i.val) + (∑ i, y i * p^i.val) =
      (∑ i, ((x i+y i)%p)*p^i.val) + (∑ i, ((x i+y i)/p)*p^(i.val+1)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (x i+y i)*p^i.val := by ring
    _ = (((x i+y i)%p) + p*((x i+y i)/p))*p^i.val := by rw [Nat.mod_add_div]
    _ = _ := by ring

theorem overflow_bit {p x y : ℕ} (hp : 0 < p) (hx : x < p) (hy : y < p) :
    (x+y)/p ≤ 1 := by
  have h : (x+y)/p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  omega

#print axioms digit_overflow
#print axioms triangular_line_cap
#print axioms line_branches
#print axioms product_mgf
#print axioms product_tail
#print axioms fiber_energy
end LogBoundCore
