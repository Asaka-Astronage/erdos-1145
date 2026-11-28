module

public import Std

@[expose] public section

/-! Erdős–Sárközy #1145, §6.1. Fixed-block multiplicities.
Here `rho` denotes the paper's least nonnegative residue ρ_Z.
All estimates concern arbitrary integer parameters, not finite samples. -/

namespace Erdos1145.FixedPair

/-- The simultaneous digit and quotient equations for one pair of block indices. -/
structure Candidate (C Z g m D Q rho R : Int) where
  k : Int
  l : Int
  carry : Int
  tau : Int
  h : Int
  l0 : 0 ≤ l
  lQ : l < Q
  tau0 : 0 ≤ tau
  tauMax : tau < 2*C*D
  carryMin : -1 ≤ carry
  carryMax : carry ≤ 1
  digitEq : g*l + h = R + carry*Q
  quotientEq : C*g*D + (Z+1)*g*tau + Z*D*l + Z*carry =
    rho + k*(Z*m-g)

theorem quotient_bound {C Z g m D Q rho R : Int}
    (x : Candidate C Z g m D Q rho R)
    (hC : 1 ≤ C) (hm : 2 ≤ m) (hD : 0 < D) (hQ : 0 < Q)
    (hmDQ : m = D*Q) (hZ : Z = 1 ∨ Z = 4) (hg : g = 1 ∨ g = -1)
    (hr0 : 0 ≤ rho) (hrM : rho < Z*m-g) :
    -50*C ≤ x.k ∧ x.k ≤ 50*C := by
  have hDle : D ≤ m := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ Q by omega) (show 0 ≤ D by omega)
    grind
  have hCD := Int.mul_le_mul_of_nonneg_left hDle (show 0 ≤ C by omega)
  have hmC := Int.mul_le_mul_of_nonneg_right hC (show 0 ≤ m by omega)
  have hDl := Int.mul_lt_mul_of_pos_left x.lQ hD
  have hDl0 := Int.mul_nonneg (show 0 ≤ D by omega) x.l0
  have hT := x.tauMax
  have hT0 := x.tau0
  have he0 := x.carryMin
  have he1 := x.carryMax
  have heq := x.quotientEq
  have hM : 0 < Z*m-g := by rcases hZ with rfl|rfl <;> rcases hg with rfl|rfl <;> omega
  have hCm2 : 2*C ≤ C*m := by
    have := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ C by omega)
    grind
  constructor
  · apply Classical.byContradiction
    intro hn
    have hb := Int.mul_lt_mul_of_pos_right (show x.k < -50*C by omega) hM
    rcases hZ with rfl|rfl <;> rcases hg with rfl|rfl <;> grind
  · apply Classical.byContradiction
    intro hn
    have hb := Int.mul_lt_mul_of_pos_right (show 50*C < x.k by omega) hM
    rcases hZ with rfl|rfl <;> rcases hg with rfl|rfl <;> grind

/-- Two feasible low remainders in a fixed (k,carry) class differ by less
than 4C. This gives a bounded code even when the remainders are large. -/
theorem remainder_spread {C Z g m D Q rho R : Int}
    (x y : Candidate C Z g m D Q rho R)
    (hD : 0 < D) (hZ : Z = 1 ∨ Z = 4) (hg : g = 1 ∨ g = -1)
    (hk : x.k = y.k) (he : x.carry = y.carry) : x.l-y.l < 4*C := by
  apply Int.lt_of_mul_lt_mul_left (a := D) _ (by omega)
  have hx := x.quotientEq
  have hy := y.quotientEq
  rw [hk, he] at hx
  have hx0 := x.tau0
  have hy0 := y.tau0
  have hxT := x.tauMax
  have hyT := y.tauMax
  rcases hZ with rfl|rfl <;> rcases hg with rfl|rfl <;> grind

private theorem eq_from_remainder {a b N : Int}
    (hab : a-b < N) (hba : b-a < N) (hmod : a % N = b % N) : a = b := by
  have ordered : ∀ x y : Int, x ≤ y → y-x < N → x%N = y%N → x=y := by
    intro x y hxy hspread hr
    have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr.symm
    rw [Int.emod_eq_of_lt (by omega) hspread] at hm
    omega
  by_cases h : a ≤ b
  · exact ordered a b h hba hmod
  · exact (ordered b a (by omega) hab hmod.symm).symm

/-- Mixed-radix encoding of k, the signed carry, and the low remainder.
The base 4C is legitimate because the remainders in each class have
diameter strictly smaller than 4C. -/
def code {C Z g m D Q rho R : Int} (x : Candidate C Z g m D Q rho R) : Int :=
  ((x.k + 50*C)*3 + (x.carry+1))*(4*C) + x.l % (4*C)

theorem code_injective {C Z g m D Q rho R : Int}
    (hC : 1 ≤ C) (hD : 0 < D) (hZ : Z = 1 ∨ Z = 4) (hg : g = 1 ∨ g = -1)
    {x y : Candidate C Z g m D Q rho R} (heq : code x = code y) : x = y := by
  have hN : 0 < 4*C := by omega
  have hN' : 4*C ≠ 0 := by omega
  have hxR := Int.emod_nonneg x.l hN'
  have hyR := Int.emod_nonneg y.l hN'
  have hxL := Int.emod_lt_of_pos x.l hN
  have hyL := Int.emod_lt_of_pos y.l hN
  have hi := congrArg (fun a => a / (4*C)) heq
  simp only [code, Int.mul_add_ediv_right _ _ hN', Int.ediv_eq_zero_of_lt hxR hxL,
    Int.ediv_eq_zero_of_lt hyR hyL, Int.add_zero] at hi
  have hx0 := x.carryMin
  have hy0 := y.carryMin
  have hx1 := x.carryMax
  have hy1 := y.carryMax
  have hk : x.k = y.k := by omega
  have he : x.carry = y.carry := by omega
  have hlmod : x.l % (4*C) = y.l % (4*C) := by
    simpa [code] using congrArg (fun a => a % (4*C)) heq
  have hl := eq_from_remainder (remainder_spread x y hD hZ hg hk he)
    (remainder_spread y x hD hZ hg hk.symm he.symm) hlmod
  have hx := x.quotientEq
  rw [hk, he, hl] at hx
  have ht : x.tau = y.tau := by
    have hy := y.quotientEq
    rcases hZ with rfl|rfl <;> rcases hg with rfl|rfl <;> grind
  have hh : x.h = y.h := by
    have hd := x.digitEq
    rw [he, hl] at hd
    have := y.digitEq
    omega
  cases x
  cases y
  congr <;> assumption

theorem code_range {C Z g m D Q rho R : Int}
    (x : Candidate C Z g m D Q rho R) (hC : 1 ≤ C)
    (hk : -50*C ≤ x.k ∧ x.k ≤ 50*C) :
    0 ≤ code x ∧ code x < ((100*C+1)*3)*(4*C) := by
  let base := 4*C
  let prefixCode := (x.k + 50*C)*3 + (x.carry+1)
  have hbase : 0 < base := by dsimp [base]; omega
  have hr0 := Int.emod_nonneg x.l (show base ≠ 0 by omega)
  have hr1 := Int.emod_lt_of_pos x.l hbase
  have he0 := x.carryMin
  have he1 := x.carryMax
  have hp0 : 0 ≤ prefixCode := by dsimp [prefixCode]; omega
  have hp1 : prefixCode + 1 ≤ (100*C+1)*3 := by dsimp [prefixCode]; omega
  have hlo := Int.mul_nonneg hp0 (Int.le_of_lt hbase)
  have hhi := Int.mul_le_mul_of_nonneg_right hp1 (Int.le_of_lt hbase)
  change 0 ≤ prefixCode*base+x.l%base ∧ prefixCode*base+x.l%base < ((100*C+1)*3)*base
  rw [Int.add_mul, Int.one_mul] at hhi
  omega

/-- Every duplicate-free family of solutions of the two equations at a
fixed block pair has size at most (100C+1)·3·4C, independently of the
indices and of the target integer. -/
theorem fixed_pair_count {C Z g m D Q rho R : Int}
    (hC : 1 ≤ C) (hm : 2 ≤ m) (hD : 0 < D) (hQ : 0 < Q)
    (hmDQ : m = D*Q) (hZ : Z = 1 ∨ Z = 4) (hg : g = 1 ∨ g = -1)
    (hr0 : 0 ≤ rho) (hrM : rho < Z*m-g)
    (xs : List (Candidate C Z g m D Q rho R)) (hd : xs.Nodup) :
    xs.length ≤ (((100*C+1)*3)*(4*C)).toNat := by
  let N := ((100*C+1)*3)*(4*C)
  have bounds (x : Candidate C Z g m D Q rho R) : 0 ≤ code x ∧ code x < N :=
    code_range x hC (quotient_bound x hC hm hD hQ hmDQ hZ hg hr0 hrM)
  let f := fun x : Candidate C Z g m D Q rho R => (code x).toNat
  have hf {x y : Candidate C Z g m D Q rho R} (h : f x = f y) : x = y := by
    apply code_injective hC hD hZ hg
    have hx := (bounds x).1
    have hy := (bounds y).1
    change (code x).toNat = (code y).toNat at h
    omega
  have hmap : (xs.map f).Nodup := hd.map f (fun _ _ hne heq => hne (hf heq))
  have hsub : xs.map f ⊆ List.range N.toNat := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    apply List.mem_range.mpr
    have hx := bounds x
    change (code x).toNat < N.toNat
    omega
  simpa [N] using hmap.length_le_of_subset hsub

end Erdos1145.FixedPair
