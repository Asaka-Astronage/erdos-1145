import Rank
import Mixed

namespace BoundedRank
open Calendar

theorem epsilon_main : epsilonTheorem := by
  intro ε he
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (4/ε) (by norm_num : (1:ℝ) < 2)
  let p : Parameters := ⟨max d 10, le_max_right ..⟩
  have hT : 4/ε ≤ p.T := by
    apply hd.le.trans
    change (2:ℝ)^d ≤ ((2^(max d 10) : ℕ) : ℝ)
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left d 10)
  let S := p.schedule
  obtain ⟨hA,hB,hA₀,hB₀,hcov⟩ :=
    S.global_coverage fun k n hk lo hi => S.covers_stage k n hk lo hi (S.occupied k)
  obtain ⟨C,hC⟩ := p.mixed_count
  exact ⟨S.A,S.B,hA,hB,hA₀,hB₀,hcov,⟨_,S.representation_bound hC⟩,
    S.rank_power he.le hA hB (fun k _ => p.rank_scale he hT k)⟩

end BoundedRank

#print axioms BoundedRank.epsilon_main
