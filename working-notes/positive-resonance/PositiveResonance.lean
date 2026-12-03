import Mathlib

/-! Arithmetic of two positive parabola branches in different moduli. -/
namespace PositiveResonance

/-- Reducing the second coordinate-sum equation to incidence on a line. -/
theorem line_equation {R : Type*} [CommRing R] (old b x h t : R) :
    old + b * (h - x)^2 = t ↔
      old + b * x^2 = (2 * b * h) * x + (t - b * h^2) := by
  constructor <;> intro eqn <;> linear_combination eqn

/-- Squaring an integer step in the two different coordinate moduli. -/
theorem two_residues (p q c h z j : ℤ) (square : h^2 = z*(c*p+q)) :
    (j*h)^2 ≡ j^2*z*(q-c*p) [ZMOD p] ∧
    (q-j*h)^2 ≡ -(j^2*z*(q-c*p)) [ZMOD q] := by
  have old : (j*h)^2 = j^2*z*(c*p+q) := by rw [mul_pow, square]; ring
  have newEq : (q-j*h)^2 = q^2-2*q*(j*h)+(j*h)^2 := by ring
  constructor
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-2*c*j^2*z, ?_⟩
    rw [old]
    ring
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-2*j^2*z-q+2*j*h, ?_⟩
    rw [newEq, old]
    ring

private theorem neg_residue (d t : ℤ) (positive : 0<t) (small : t<d) :
    (-t) % d = d-t := by
  have shifted : -t ≡ d-t [ZMOD d] :=
    Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  change (-t)%d = (d-t)%d at shifted
  rw [shifted, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Both coordinates have one and the same integer sum throughout the range.
The modulus returned for the ordinate is selected by the sign of the imbalance. -/
theorem same_standard_sum (p q c h z j : ℤ) (square : h^2 = z*(c*p+q))
    (p_lt_q : p<q) (j_pos : 0<j) (z_pos : 0<z)
    (nonzero : q ≠ c*p) (small : |j^2*z*(q-c*p)|<p) :
    j*h + (q-j*h) = q ∧
    (j*h)^2 % p + (q-j*h)^2 % q = (if c*p<q then q else p) := by
  obtain ⟨old, newEq⟩ := two_residues p q c h z j square
  let v := j^2*z*(q-c*p)
  change (j*h)^2 % p = v % p at old
  change (q-j*h)^2 % q = (-v) % q at newEq
  change |v|<p at small
  constructor
  · ring
  rw [old, newEq]
  by_cases sign : c*p<q
  · simp only [ite_eq_left sign]
    have pos : 0<v := by dsimp [v]; exact mul_pos (by positivity) (by omega)
    rw [abs_of_pos pos] at small
    rw [Int.emod_eq_of_lt (by omega) small, neg_residue q v pos (by omega)]
    ring
  · simp only [ite_eq_right sign]
    have neg : v<0 := by
      dsimp [v]
      exact mul_neg_of_pos_of_neg (by positivity) (by omega)
    rw [abs_of_neg neg] at small
    have oldNeg := neg_residue p (-v) (by omega) small
    rw [neg_neg] at oldNeg
    rw [oldNeg, Int.emod_eq_of_lt (by omega) (by omega)]
    ring

/-- All positive steps in the explicitly certified finite example fit inside
both raw coordinate ranges and have ordinate sum equal to the old prime. -/
theorem example_branches (j : ℤ) (j_pos : 1≤j) (j_le : j≤310689) :
    let p : ℤ := 292926838263124727
    let q : ℤ := 7909024633104367603
    let h : ℤ := 942829207552
    0<j*h ∧ j*h<p ∧ (j*h)^2 % p + (q-j*h)^2 % q = p := by
  dsimp only
  have ej : j^2 ≤ 310689^2 := by exact sq_le_sq' (by omega) (by omega)
  have ej0 : 0≤j^2 := sq_nonneg j
  have branch := same_standard_sum 292926838263124727 7909024633104367603 27
    942829207552 56197 j (by norm_num) (by norm_num) (by omega) (by norm_num)
    (by norm_num) (by norm_num; omega)
  norm_num at branch
  exact ⟨by omega, by omega, branch⟩

/-- A single old-modulus residue distributes among at most `l` actual sums. -/
theorem compress_integer_sums {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (N l rem k : ℕ) (positive : 0<N) (bound : ∀ i ∈ s, f i < l*N)
    (fixed : ∀ i ∈ s, f i % N = rem) (large : l*k<s.card) :
    ∃ n, k < (s.filter fun i => f i = n).card := by
  classical
  have maps : ∀ i ∈ s, f i / N ∈ Finset.range l := by
    intro i hi
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul positive).mpr (bound i hi))
  obtain ⟨b, _, many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    maps (by simpa using large)
  refine ⟨N*b + rem, many.trans_le (Finset.card_le_card ?_)⟩
  intro i hi
  obtain ⟨inside, quotient⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨inside, ?_⟩
  have parts := Nat.div_add_mod (f i) N
  rw [quotient, fixed i inside] at parts
  exact parts.symm

/-- Two fixed raw coordinate sums give a fixed residue of the *integer*
sum of the old and new CRT representatives. -/
theorem crt_sum_class (d e dd ee : ℕ) (co : d.Coprime e) (co' : dd.Coprime ee)
    (hd : d ∣ dd) (he : e ∣ ee) (x u y v : ℕ) :
    ((Nat.chineseRemainder co x u : ℕ) + (Nat.chineseRemainder co' y v : ℕ))
      ≡ (Nat.chineseRemainder co (x+y) (u+v) : ℕ) [MOD d*e] := by
  apply Nat.chineseRemainder_modEq_unique
  · exact (Nat.chineseRemainder co x u).prop.1.add
      (Nat.ModEq.of_dvd hd (Nat.chineseRemainder co' y v).prop.1)
  · exact (Nat.chineseRemainder co x u).prop.2.add
      (Nat.ModEq.of_dvd he (Nat.chineseRemainder co' y v).prop.2)

end PositiveResonance
