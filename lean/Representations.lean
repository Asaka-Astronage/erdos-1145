module

public import Mathlib.Data.Finset.NatAntidiagonal
public import RankLimit
public import Cofinite

@[expose] public section

namespace Erdos1145.Construction

open Filter Topology

/-- The ordered pairs counted by the two-set representation function. -/
noncomputable def pairs (X Y : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter fun ab => ab.1 ∈ X ∧ ab.2 ∈ Y

theorem mem_pairs {X Y : Set ℕ} {n a b : ℕ} :
    (a,b) ∈ pairs X Y n ↔ a ∈ X ∧ b ∈ Y ∧ a+b=n := by
  classical
  simp [pairs,and_comm,and_left_comm]

theorem positive_values (s : Bool) (c : Code) : 0 < val s c :=
  lt_of_lt_of_le (Nat.mul_pos (by decide : 0<C) (pow_pos (by decide) _)) (block_bounds s c).1

theorem eventually_positive_count {n : ℕ} (hn : 5*start first ≤ 2*n) :
    0 < (pairs A B n).card := by
  obtain ⟨a,ha,b,hb,h⟩ := eventual_coverage hn
  exact Finset.card_pos.mpr ⟨(a,b),mem_pairs.mpr ⟨ha,hb,h⟩⟩

/-- For a sum n, the larger summand comes from one of at most two block
indices. The same window works for every representation and both orientations. -/
theorem larger_block_window (n : ℕ) : ∃ j : ℕ, ∀ (c d : Code),
    val false c+val true d=n → max c.i d.i=j ∨ max c.i d.i=j+1 := by
  have hu : ∃ k, n < start k := by
    refine ⟨n+1,?_⟩
    have hpow : n+1 < 2^(n+1) := Nat.lt_two_pow_self
    have h := Nat.pow_le_pow_left (by decide : 2 ≤ 4) (n+1)
    have hc := Nat.mul_le_mul_right (4^(n+1)) (by decide : 1 ≤ C)
    unfold start
    omega
  let k := Nat.find hu
  have hk : n < start k := Nat.find_spec hu
  refine ⟨k-2,?_⟩
  intro c d hs
  let z := max c.i d.i
  have mono {a b : ℕ} (h : a ≤ b) : start a ≤ start b :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) h)
  obtain ⟨hc,hc'⟩ := block_bounds false c
  obtain ⟨hd,hd'⟩ := block_bounds true d
  have hz : start z ≤ n := by cases max_cases c.i d.i with
    | inl h => dsimp [z]; rw [h.1]; omega
    | inr h => dsimp [z]; rw [h.1]; omega
  have ltz : z < k := by
    by_contra! h
    have := mono h
    omega
  have hcz := mono (Nat.succ_le_succ (le_max_left c.i d.i))
  have hdz := mono (Nat.succ_le_succ (le_max_right c.i d.i))
  have hstep : start (z+2) = 4*start (z+1) := by unfold start; rw [pow_succ (n:=z+1)]; ring
  have tail : n < start (z+2) := by change start (c.i+1) ≤ start (z+1) at hcz; change start (d.i+1) ≤ start (z+1) at hdz; omega
  have ku : k ≤ z+2 := Nat.find_min' hu tail
  change z=k-2 ∨ z=k-2+1
  omega

/-- The other conclusions of the counterexample are discharged here. The
single remaining input has the quantifiers of the required global bound. -/
theorem counterexample_of_bounded
    (h : ∃ M : ℕ, ∀ n, (pairs A B n).card ≤ M) :
    ∃ X Y : Set ℕ, X.Infinite ∧ Y.Infinite ∧ 0 ∉ X ∧ 0 ∉ Y ∧
      Tendsto (fun n => (Nat.nth (· ∈ X) n : ℝ)/(Nat.nth (· ∈ Y) n : ℝ)) atTop (𝓝 1) ∧
      (∃ N : ℕ, ∀ n ≥ N, 0 < (pairs X Y n).card) ∧
      ∃ M : ℕ, ∀ n, (pairs X Y n).card ≤ M := by
  refine ⟨A,B,A_infinite,B_infinite,?_,?_,rank_ratio,⟨5*start first,?_⟩,h⟩
  · rintro ⟨c,hc⟩; have := positive_values false c; omega
  · rintro ⟨c,hc⟩; have := positive_values true c; omega
  · intro n hn; exact eventually_positive_count (by omega)

end Erdos1145.Construction
