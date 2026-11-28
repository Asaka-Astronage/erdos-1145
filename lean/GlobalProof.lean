module

public import FarTotal

@[expose] public section

namespace Erdos1145.Construction

open Filter Topology

/-- The uniform strict numerical bound in the research manuscript. -/
theorem representation_bound (n : ℕ) : (pairs A B n).card < 10^7*C^2 := by
  have h := bounded_of_far (4*Far.blockBound) Far.far_count n
  exact lt_of_le_of_lt h (by decide)

/-- The full counterexample for positive integers and eventual additive
coverage. Pairs are ordered and the enumerations are the canonical ones. -/
theorem erdos_sarkozy_counterexample :
    ∃ X Y : Set ℕ, X.Infinite ∧ Y.Infinite ∧ 0 ∉ X ∧ 0 ∉ Y ∧
      Tendsto (fun n => (Nat.nth (· ∈ X) n : ℝ)/(Nat.nth (· ∈ Y) n : ℝ)) atTop (𝓝 1) ∧
      (∃ N : ℕ, ∀ n ≥ N, 0 < (pairs X Y n).card) ∧
      ∃ M : ℕ, ∀ n, (pairs X Y n).card ≤ M :=
  counterexample_of_bounded ⟨10^7*C^2,fun n => (representation_bound n).le⟩

end Erdos1145.Construction
