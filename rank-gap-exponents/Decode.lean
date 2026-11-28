import Epochs
import Readout

noncomputable section
open Finset
namespace BoundedRank
namespace Calendar.Parameters
open Schedule

variable (p : Parameters)

theorem auxiliaryAt {w : ℕ} {x : Birth} (hx : x ∈ p.aux (p.absoluteIndex w)) :
    AuxiliaryAt p.schedule w (p.factor x) where
  dvd := by
    change p.full x ∣ p.data.modulus w
    rw [p.modulus_eq]
    exact dvd_prod_of_mem _ hx
  project := fun z hz => (ProductBasis.mem_C _ _).mp hz ⟨x,hx⟩

def cost := max (9*pairBound p.R) (3*fiberBound p.R) + 1
def budget := p.cost ^ (2*p.period)
theorem cost_pos : 0 < p.cost := Nat.succ_pos _

theorem residue_prod {α ι : Type*} {V : Finset α} (f : α → ℕ) (I : Finset ι) (m : ι → ℕ)
    (cop : (I : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    (h : ∀ i ∈ I, OneResidue V f (m i)) : OneResidue V f (∏ i ∈ I, m i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact fun _ _ _ _ => by simp [Nat.ModEq,Nat.mod_one]
  | @insert i I hi ih =>
    rw [prod_insert hi]
    apply (h i (mem_insert_self ..)).combine (ih (cop.mono (by simp)) (fun j hj => h j (mem_insert_of_mem hj)))
    apply Nat.Coprime.prod_right
    intro j hj
    exact cop (by simp) (by simp [hj]) (by rintro rfl; exact hi hj)

theorem branch_factors {α ι : Type*} {V : Finset α} {f : α → ℕ} (I : Finset ι) (m : ι → ℕ)
    (card : I.card ≤ 2*p.period) (cop : (I : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    (step : ∀ i ∈ I, ∀ U ⊆ V, Branch U (fun W => OneResidue W f (m i)) p.cost) :
    Branch V (fun W => OneResidue W f (∏ i ∈ I, m i)) p.budget := by
  apply (branch_product V I m (fun _ => p.cost) cop step).weaken _ (fun _ _ h => h)
  simpa [budget] using Nat.pow_le_pow_right p.cost_pos card

/-- A fixed sum, current stage and anchor, and a fixed old interval. -/
structure Slice (p : Parameters) (n k t w : ℕ) (s : Side) (V : Finset Rep) : Prop where
  current : ∀ x ∈ V, p.schedule.Current n k s t x
  block : ∀ x ∈ V, p.blk (stageAt s.other x)=w

namespace Slice
variable {p : Parameters} {n k t w : ℕ} {s : Side} {V : Finset Rep}

theorem mono (h : p.Slice n k t w s V) {U : Finset Rep} (sub : U ⊆ V) :
    p.Slice n k t w s U := ⟨fun x hx => h.current x (sub hx),fun x hx => h.block x (sub hx)⟩
theorem total (h : p.Slice n k t w s V) (x : Rep) (hx : x ∈ V) :
    p.schedule.value s.other x + p.schedule.value s x=n := by
  exact (Nat.add_comm ..).trans ((h.current x hx).valid.total s)

theorem old_label (h : p.Slice n k t w s V) {i : Birth} (ha : i ∈ p.aux (p.absoluteIndex w)) :
    ∀ x ∈ V, Shifted (p.factor i).basis (p.grid w) (p.grid w*(p.schedule.value s.other x/p.grid w)) := by
  intro x hx
  apply auxiliary_shift (p.auxiliaryAt ha)
  have ch := (h.current x hx).valid.cand s.other
  have sh := p.schedule.shifted_point ch s.other
  let v := p.schedule.value s.other x
  change Shifted (p.data.basis (p.blk (stageAt s.other x))) (p.grid (p.blk (stageAt s.other x)))
    (p.grid (p.blk (stageAt s.other x))*(v/p.grid (p.blk (stageAt s.other x)))) at sh
  rwa [h.block x hx] at sh

theorem new_label (h : p.Slice n k t w s V) {i : Birth} (ha : i ∈ p.aux (p.index k)) :
    ∀ x ∈ V, Shifted (p.factor i).basis (p.grid (p.blk k))
      (p.grid (p.blk k)*(p.schedule.value s x/p.grid (p.blk k))) := by
  intro x hx
  apply auxiliary_shift (p.auxiliaryAt (w := p.blk k) ha)
  have sh := p.schedule.shifted_point ((h.current x hx).valid.cand s) s
  let v := p.schedule.value s x
  change Shifted (p.data.basis (p.blk (stageAt s x))) (p.grid (p.blk (stageAt s x)))
    (p.grid (p.blk (stageAt s x))*(v/p.grid (p.blk (stageAt s x)))) at sh
  rwa [(h.current x hx).stage] at sh

theorem current_coord (h : p.Slice n k t w s V) {F : Factor p.R}
    (bare : F.D ∣ p.d k ∧ F.E ∣ p.e k) :
    OneResidue V (p.schedule.value s.other) (s.coord F.D F.E) := by
  apply (p.schedule.fixed_anchor h.current).reduce
  rw [p.schedule.anchorMod_eq]
  exact (s.coord_dvd bare.1 bare.2).trans (dvd_mul_right ..)

theorem old_coord (h : p.Slice n k t w s V) {i : Birth} (ho : i ∈ p.naked (p.absoluteIndex w)) :
    OneResidue V (p.schedule.value s.other) (s.other.coord (p.factor i).D (p.factor i).E) := by
  apply OneResidue.zero
  intro x hx
  have j := (h.current x hx).valid.active s.other
  have hi : p.index (stageAt s.other x) = p.absoluteIndex w := congrArg (p.period+·) (h.block x hx)
  have he := p.naked_factor (k := stageAt s.other x) (hi ▸ ho)
  exact (s.other.coord_dvd he.1 he.2).trans (p.schedule.factor_dvd_point j _ _)

theorem double_bare (h : p.Slice n k t w s V) {i : Birth}
    (ho : i ∈ p.naked (p.absoluteIndex w)) (hn : i ∈ p.naked (p.index k)) :
    OneResidue V (p.schedule.value s.other) (p.full i) := by
  have a := h.current_coord (p.naked_factor hn)
  have b := h.old_coord ho
  cases s
  · exact a.combine b (p.factor i).cop
  · exact b.combine a (p.factor i).cop

theorem old_grid (h : p.Slice n k t w s V) (hw : p.absoluteIndex w ≤ p.index k)
    (near : p.index k-p.gridAge ≤ p.absoluteIndex w) :
    OneResidue V (p.schedule.value s.other) (p.grid w) := by
  apply residue_prod
  · intro i hi j hj ne
    exact p.full_cop (p.mem_naked.mp (p.grid_naked hi)).1 (p.mem_naked.mp (p.grid_naked hj)).1 ne _ _
  · intro i hi
    exact h.double_bare (p.grid_naked hi) (p.old_grid_still_naked hw near hi)

theorem thin_old (h : p.Slice n k t w s V) {i : Birth} (aux : i ∈ p.aux (p.absoluteIndex w))
    (hn : i ∈ p.naked (p.index k)) (ro : OneResidue V (p.schedule.value s.other) (p.grid w)) :
    Branch V (fun U => OneResidue U (p.schedule.value s.other) (p.full i)) p.cost := by
  have h' := branch_thin V (p.factor i) s _ _ ro (h.old_label aux) (h.current_coord (p.naked_factor hn))
  exact h'.weaken ((le_max_right ..).trans (Nat.le_succ _)) (fun _ _ h => h)

theorem thin_new (h : p.Slice n k t w s V) {i : Birth} (aux : i ∈ p.aux (p.index k))
    (ho : i ∈ p.naked (p.absoluteIndex w))
    (rn : OneResidue V (p.schedule.value s.other) (p.grid (p.blk k))) :
    Branch V (fun U => OneResidue U (p.schedule.value s.other) (p.full i)) p.cost := by
  have h' := branch_thin V (p.factor i) s.other _ _ (rn.partner h.total) (h.new_label aux)
    ((h.old_coord ho).partner h.total)
  apply h'.weaken ((le_max_right ..).trans (Nat.le_succ _))
  intro U sub hr
  exact hr.partner (fun x hx => (h.current x (sub hx)).valid.total s)

theorem new_grid (h : p.Slice n k t w s V) (hw : p.absoluteIndex w ≤ p.index k)
    (near : p.index k-p.gridAge ≤ p.absoluteIndex w) :
    Branch V (fun U => OneResidue U (p.schedule.value s.other) (p.grid (p.blk k))) p.budget := by
  apply p.branch_factors
  · exact (card_le_card (fun _ hi => (p.mem_naked.mp (p.grid_naked hi)).1)).trans (p.window_card _)
  · intro i hi j hj ne
    exact p.full_cop (p.mem_naked.mp (p.grid_naked hi)).1 (p.mem_naked.mp (p.grid_naked hj)).1 ne _ _
  · intro i hi U sub
    have h' := h.mono sub
    have w' := p.new_grid_in_old hw near hi
    by_cases ha : i ∈ p.aux (p.absoluteIndex w)
    · exact h'.thin_old ha (p.grid_naked hi) (h'.old_grid hw near)
    · exact (branch_of_known (h'.double_bare (p.mem_naked.mpr ⟨w',ha⟩) (p.grid_naked hi))).weaken
        p.cost_pos (fun _ _ h => h)

theorem old_aux (h : p.Slice n k t w s V) (hw : p.absoluteIndex w ≤ p.index k)
    (near : p.index k-p.gridAge ≤ p.absoluteIndex w)
    (rn : OneResidue V (p.schedule.value s.other) (p.grid (p.blk k))) :
    Branch V (fun U => OneResidue U (p.schedule.value s.other) (p.data.modulus w)) p.budget := by
  rw [p.modulus_eq]
  apply p.branch_factors _ _ (p.aux_card _)
  · intro i hi j hj ne
    exact p.full_cop (p.aux_subset _ hi) (p.aux_subset _ hj) ne _ _
  · intro i hi U sub
    have h' := h.mono sub
    have ro := h'.old_grid hw near
    by_cases cur : i ∈ p.aux (p.index k)
    · have a := branch_common U (p.factor i) _ _ _ _ n h'.total ro
        ((rn.mono sub).partner h'.total) (h'.old_label hi) (h'.new_label cur)
      exact a.weaken ((le_max_left ..).trans (Nat.le_succ _)) (fun _ _ h => h)
    · exact h'.thin_old hi (p.mem_naked.mpr ⟨p.near_window hw near (Or.inr hi),cur⟩) ro

end Slice
end Calendar.Parameters
end BoundedRank
