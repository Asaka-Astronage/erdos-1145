import ScheduleBuild

noncomputable section
open Finset
namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

def firstStage (v : ℕ) := p.clock.time (p.absoluteIndex v)-p.clock.time p.period

theorem first_time (v : ℕ) : p.now (p.firstStage v) = p.clock.time (p.absoluteIndex v) := by
  have := p.clock.time_strict.monotone (Nat.le_add_right p.period v)
  unfold firstStage now Clock.absTime absoluteIndex
  omega
theorem last_time (v : ℕ) : p.now (p.endStage v)+1 = p.clock.time (p.absoluteIndex v+1) := by
  have h := p.clock.time_strict (show p.period < p.period+v+1 by omega)
  unfold now Clock.absTime endStage Clock.last absoluteIndex
  omega
theorem block_first (v : ℕ) : p.blk (p.firstStage v)=v := by
  apply p.clock.block_of_mem
  · exact (p.first_time _).ge
  · exact (p.first_time v).trans_lt (p.clock.time_strict (Nat.lt_succ_self _))
theorem block_last (v : ℕ) : p.blk (p.endStage v)=v := p.clock.block_last ..
theorem end_index (v : ℕ) : p.index (p.endStage v) = p.absoluteIndex v :=
  congrArg (p.period+·) (p.block_last v)
theorem first_index (v : ℕ) : p.index (p.firstStage v) = p.absoluteIndex v :=
  congrArg (p.period+·) (p.block_first v)
theorem in_epoch {j v : ℕ} (h : p.blk j = v) : p.firstStage v ≤ j ∧ j ≤ p.endStage v := by
  have h₁ := p.index_lo j
  have h₂ := p.index_hi j
  have hi : p.index j = p.absoluteIndex v := congrArg (p.period+·) h
  rw [hi] at h₁ h₂
  have h₃ := p.first_time v
  have h₄ := p.last_time v
  unfold now Clock.absTime at h₁ h₂ h₃ h₄
  omega

theorem last_prepared (w : ℕ) : p.growing (p.endStage w) = p.weight (p.absoluteIndex w) := by
  unfold growing weight
  rw [p.end_index]
  have := p.last_time w
  rw [p.clock.time_succ] at this
  have := p.clock.step_pos (p.absoluteIndex w-p.period)
  rw [min_eq_left]
  omega

/-- Generations represented at the end of an interval. The preparing slot
has by then reached the value for its next use. -/
def completed (w : ℕ) (x : Birth) : Birth :=
  if x.1=p.absoluteIndex w-p.period then (p.absoluteIndex w,x.2) else x

theorem same_slot_past {j i : ℕ} (hi : p.period ≤ i) (h : j=i-p.period) (b : Bool) :
    p.slot (j,b)=p.slot (i,b) := by
  have e := Nat.add_mod_right (i-p.period) p.period
  rw [Nat.sub_add_cancel hi] at e
  simp only [slot,h,e]
theorem completed_slot (w : ℕ) (x : Birth) : p.slot (p.completed w x) = p.slot x := by
  unfold completed
  split
  next h => exact (p.same_slot_past (Nat.le_add_right p.period w) h x.2).symm
  next => rfl

theorem completed_coords (w : ℕ) (x : Birth) :
    (p.factor (p.completed w x)).D = p.D x (p.atWeight (p.endStage w) x) ∧
    (p.factor (p.completed w x)).E = p.E x (p.atWeight (p.endStage w) x) := by
  have h : p.weight (p.completed w x).1 = p.atWeight (p.endStage w) x := by
    rw [atWeight,p.end_index,p.last_prepared]
    unfold completed
    split <;> rfl
  change p.D _ _ = _ ∧ p.E _ _ = _
  simp only [D,E,primeD,primeE,p.completed_slot,h,and_self]

theorem same_factor_dvd {x y : Birth} (hs : p.slot x = p.slot y) (hw : x.1 ≤ y.1) :
    (p.factor x).D ∣ (p.factor y).D ∧ (p.factor x).E ∣ (p.factor y).E := by
  have we : p.weight x.1 ≤ p.weight y.1 := Nat.mul_le_mul_left _ (p.clock.step_mono hw)
  change p.D x _ ∣ p.D y _ ∧ p.E x _ ∣ p.E y _
  simp only [D,E,primeD,primeE,hs]
  exact ⟨p.weight_dvd we,p.weight_dvd we⟩

theorem active_index (v : ℕ) : p.period ≤ p.absoluteIndex v := Nat.le_add_right ..
theorem short_aux_source {w i : ℕ} (h : w+p.waitAge > i)
    {x : Birth} (hx : x ∈ p.aux i) : x.1 < w := by have := p.mem_aux.mp hx; omega
theorem near_window {w i : ℕ} (hw : w ≤ i) (hn : i-p.gridAge ≤ w)
    {x : Birth} (hx : x ∈ p.gridSet w ∨ x ∈ p.aux w) : x ∈ p.window i := by
  have hm : p.gridAge+p.gridEnd ≤ p.period := by
    unfold gridAge gridEnd period
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hD := (p.retire_le x.2).trans p.gridAge_le_end
  rw [mem_window]
  rcases hx with h|h
  · have := p.mem_grid.mp h; omega
  · have := p.mem_aux.mp h; omega
theorem old_grid_still_naked {w i : ℕ} (hw : w ≤ i) (hn : i-p.gridAge ≤ w)
    {x : Birth} (hx : x ∈ p.gridSet w) : x ∈ p.naked i := by
  have h := p.mem_grid.mp hx
  have hd := p.retire_le x.2
  exact p.mem_naked.mpr ⟨p.near_window hw hn (Or.inl hx), fun hx' => by have := p.mem_aux.mp hx'; omega⟩
theorem new_grid_in_old {w i : ℕ} (hw : w ≤ i) (hn : i-p.gridAge ≤ w)
    {x : Birth} (hx : x ∈ p.gridSet i) : x ∈ p.window w := by
  have h := p.mem_grid.mp hx
  have := p.gridEnd_le_period
  exact p.mem_window.mpr ⟨by omega,by omega⟩

/-- At a short crossing, every old end factor is bare now (possibly at
a larger power), or was already complete throughout the old interval. -/
theorem read_short {k w : ℕ} (hw : p.absoluteIndex w < p.index k)
    (hs : p.index k < p.absoluteIndex w + p.waitAge) {x : Birth}
    (hx : x ∈ p.naked (p.absoluteIndex w)) :
    ((p.factor (p.completed w x)).D ∣ p.d k ∧ (p.factor (p.completed w x)).E ∣ p.e k) ∨
    (p.completed w x ∈ p.aux (p.index k) ∧ p.completed w x = x) := by
  let j := p.completed w x
  have hr := p.mem_window.mp (p.mem_naked.mp hx).1
  have hm := p.active_index w
  have bounds : p.absoluteIndex w-p.period < j.1 ∧ j.1 ≤ p.absoluteIndex w := by
    dsimp only [j,completed]
    split <;> (try dsimp only) <;> have := p.period_pos <;> omega
  by_cases present : p.index k-p.period ≤ j.1
  · have win : j ∈ p.window (p.index k) := p.mem_window.mpr ⟨present,by omega⟩
    by_cases haux : j ∈ p.aux (p.index k)
    · apply Or.inr
      refine ⟨haux,?_⟩
      have hh := p.short_aux_source hs haux
      change p.completed w x = x
      unfold j completed at hh
      unfold completed
      split <;> rename_i h
      · simp [h] at hh
      · rfl
    · exact Or.inl (p.naked_factor (p.mem_naked.mpr ⟨win,haux⟩))
  · let y : Birth := (j.1+p.period,j.2)
    have hy : y ∈ p.naked (p.index k) := by
      have hb := (p.wait_le_retire false).trans (p.retire_le_period false)
      rw [mem_naked,mem_window,mem_aux]
      dsimp [y]
      omega
    have sl : p.slot j = p.slot y := by simp [y,slot,Nat.add_mod_right]
    have hd := p.same_factor_dvd sl (Nat.le_add_right j.1 _)
    have h := p.naked_factor hy
    exact Or.inl ⟨hd.1.trans h.1,hd.2.trans h.2⟩

end BoundedRank.Calendar.Parameters
