import Mathlib

open Filter
open scoped Pointwise

namespace BoundedRank

/-- 順序つき表現の集合。`Statement.lean` の `pairs` と同じ定義。 -/
noncomputable def pairsE (A B : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter fun ab =>
    ab.1 ∈ A ∧ ab.2 ∈ B

def epsilonTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (∀ᶠ n : ℕ in atTop, n ∈ A + B) ∧
      (∃ K : ℕ, ∀ n : ℕ, (pairsE A B n).card ≤ K) ∧
      Asymptotics.IsBigO atTop
        (fun m : ℕ => (Nat.nth (· ∈ A) m : ℝ) - (Nat.nth (· ∈ B) m : ℝ))
        (fun m : ℕ => (Nat.nth (· ∈ A) m : ℝ) ^ ε)

end BoundedRank
