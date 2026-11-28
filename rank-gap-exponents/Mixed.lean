import Congruences

open Finset
namespace BoundedRank.Calendar.Parameters
open Schedule
variable (p : Parameters)

noncomputable def blockBudget := p.budget*(p.budget*(p.budget*(p.data.K₀+p.data.B₀)))

private theorem branch_pay {α : Type*} {T : Finset α} {P : Finset α → Prop} {C b : ℕ}
    (h : Branch T P C) (bound : ∀ U ⊆ T, P U → U.card ≤ b) : T.card ≤ C*b := h b bound

theorem budget_pos : 0 < p.budget := pow_pos p.cost_pos _
theorem capacity_pos : 0 < p.data.K₀+p.data.B₀ := by unfold StageData.K₀; omega

theorem count_epoch {n k t w : ℕ} {s : Side} {V : Finset Rep} (h : p.Slice n k t w s V)
    (hw : p.absoluteIndex w ≤ p.index k) : V.card ≤ p.blockBudget := by
  have hb := p.budget_pos
  have hc := p.capacity_pos
  by_cases far : p.absoluteIndex w+p.gridAge < p.index k
  · exact (h.far_count far).trans (Nat.mul_pos hb (Nat.mul_pos hb (Nat.mul_pos hb hc)))
  have near : p.index k-p.gridAge ≤ p.absoluteIndex w := by omega
  apply branch_pay (h.new_grid hw near)
  intro U sub rn
  have hu := h.mono sub
  apply branch_pay (hu.old_aux hw near rn)
  intro W within aux
  have hw' := hu.mono within
  have sameOr : w ≤ p.blk k := Nat.le_of_add_le_add_left hw
  rcases sameOr.eq_or_lt with same|before
  · exact (hw'.same_count same aux (hw'.old_grid hw near)).trans
      ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ hb))
  have older : p.absoluteIndex w < p.index k := Nat.add_lt_add_left before _
  by_cases short : p.index k < p.absoluteIndex w+p.waitAge
  · apply branch_pay (hw'.end_bare older short (rn.mono within))
    intro Z inside extra
    have hz := hw'.mono inside
    exact hz.previous_count before extra (aux.mono inside) (hz.old_grid hw near)
  · apply branch_pay (hw'.long_bare hw (rn.mono within))
    intro Z inside read
    exact ((hw'.mono inside).long_count near (by omega) (aux.mono inside) read).trans hc

/-- A fixed current anchor has one class for the very small stages and at
most reach+1 further old intervals. All constants depend only on the schedule. -/
theorem mixed_count : ∃ C : ℕ, ∀ (V : Finset Rep) (n k : ℕ) (s : Side) (t : ℕ),
    (∀ x ∈ V, p.schedule.Current n k s t x) → V.card ≤ C := by
  classical
  refine ⟨1+(p.reach+1)*p.blockBudget,?_⟩
  intro V n k s t h
  apply count_split V (fun x => p.index (stageAt s.other x)+p.reach < p.index k)
  · exact fun U sub ht => p.tiny_count U (fun x hx => h x (sub hx)) ht
  · intro U sub hn
    let I := Icc (p.blk k-p.reach) (p.blk k)
    have count := count_cert U I (fun x w => p.blk (stageAt s.other x)=w)
      (b := p.blockBudget) (by
        intro x hx
        have hu := (h x (sub hx)).before
        have mono := p.clock.block_mono p.period hu.le
        change p.blk (stageAt s.other x) ≤ p.blk k at mono
        have hh := hn x hx
        unfold index at hh
        exact ⟨_,mem_Icc.mpr ⟨by omega,mono⟩,rfl⟩) (by
        intro w hw W within eq
        have hw' := (mem_Icc.mp hw).2
        exact p.count_epoch ⟨fun x hx => h x (sub (within hx)),eq⟩ (Nat.add_le_add_left hw' _))
    apply count.trans (Nat.mul_le_mul_right _ ?_)
    unfold I
    rw [Nat.card_Icc]
    omega

end BoundedRank.Calendar.Parameters
