import Decode

open Finset
noncomputable section
namespace BoundedRank.Calendar.Parameters
open Schedule
variable (p : Parameters)

def readSet (k w : ℕ) := (p.naked (p.absoluteIndex w)).filter fun x =>
  x.1 ≠ p.absoluteIndex w-p.period ∧ p.index k-p.period ≤ x.1
def coord (x : Birth) (s : Side) := s.coord (p.factor x).D (p.factor x).E
def readMod (k w : ℕ) (s : Side) := ∏ x ∈ p.readSet k w, p.coord x s

theorem end_factor (w : ℕ) (s : Side) :
    p.schedule.factorMod (p.endStage w) s = ∏ x ∈ p.naked (p.absoluteIndex w), p.coord (p.completed w x) s := by
  cases s <;> simp only [Schedule.factorMod,Side.coord,coord]
  · change (∏ x ∈ p.naked (p.index (p.endStage w)), p.D x (p.atWeight (p.endStage w) x)) = _
    rw [p.end_index]
    exact prod_congr rfl fun x _ => (p.completed_coords w x).1.symm
  · change (∏ x ∈ p.naked (p.index (p.endStage w)), p.E x (p.atWeight (p.endStage w) x)) = _
    rw [p.end_index]
    exact prod_congr rfl fun x _ => (p.completed_coords w x).2.symm

theorem completed_read {k w : ℕ} {x : Birth} (hx : x ∈ p.readSet k w) : p.completed w x=x :=
  ite_eq_right (mem_filter.mp hx).2.1
theorem read_dvd_end (k w : ℕ) (s : Side) : p.readMod k w s ∣ p.schedule.factorMod (p.endStage w) s := by
  rw [p.end_factor]
  unfold readMod
  calc
    _ = ∏ x ∈ p.readSet k w, p.coord (p.completed w x) s := prod_congr rfl (fun _ hx => by rw [p.completed_read hx])
    _ ∣ _ := prod_dvd_prod_of_subset _ _ _ (filter_subset ..)

theorem end_coprime (w : ℕ) (s : Side) :
    (p.naked (p.absoluteIndex w) : Set Birth).Pairwise fun x y =>
      (p.coord (p.completed w x) s).Coprime (p.coord (p.completed w y) s) := by
  intro x hx y hy hne
  have h := p.full_cop (p.mem_naked.mp hx).1 (p.mem_naked.mp hy).1 hne
    (p.atWeight (p.endStage w) x) (p.atWeight (p.endStage w) y)
  have dvd (j : Birth) : p.coord (p.completed w j) s ∣
      p.D j (p.atWeight (p.endStage w) j)*p.E j (p.atWeight (p.endStage w) j) := by
    rw [←(p.completed_coords w j).1,←(p.completed_coords w j).2]
    exact s.coord_dvd_N _
  exact Nat.Coprime.of_dvd_left (dvd x) (Nat.Coprime.of_dvd_right (dvd y) h)

namespace Slice
variable {p : Parameters} {n k t w : ℕ} {s : Side} {V : Finset Rep}

theorem end_bare (h : p.Slice n k t w s V) (hw : p.absoluteIndex w < p.index k)
    (short : p.index k < p.absoluteIndex w+p.waitAge)
    (rn : OneResidue V (p.schedule.value s.other) (p.grid (p.blk k))) :
    Branch V (fun U => OneResidue U (p.schedule.value s.other) (p.schedule.factorMod (p.endStage w) s)) p.budget := by
  rw [p.end_factor]
  apply p.branch_factors _ _ ((card_le_card sdiff_subset).trans (p.window_card _)) (p.end_coprime ..)
  intro x hx U sub
  rcases p.read_short hw short hx with bare | ⟨aux,e⟩
  · exact (branch_of_known ((h.mono sub).current_coord bare)).weaken p.cost_pos (fun _ _ hr => hr)
  · rw [e] at aux ⊢
    exact ((h.mono sub).thin_new aux hx (rn.mono sub)).weaken le_rfl (fun _ _ hr => hr.reduce (s.coord_dvd_N _))

theorem long_bare (h : p.Slice n k t w s V) (hw : p.absoluteIndex w ≤ p.index k)
    (rn : OneResidue V (p.schedule.value s.other) (p.grid (p.blk k))) :
    Branch V (fun U => OneResidue U (p.schedule.value s.other) (p.readMod k w s)) p.budget := by
  apply p.branch_factors
  · exact (card_le_card (filter_subset ..)).trans ((card_le_card sdiff_subset).trans (p.window_card _))
  · intro x hx y hy ne
    have cop := p.end_coprime w s (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne
    simpa only [p.completed_read hx,p.completed_read hy] using cop
  · intro x hx U sub
    obtain ⟨old,_,present⟩ := mem_filter.mp hx
    have hl := (p.mem_window.mp (p.mem_naked.mp old).1).2
    have win := p.mem_window.mpr ⟨present,hl.trans_le hw⟩
    by_cases ha : x ∈ p.aux (p.index k)
    · exact ((h.mono sub).thin_new ha old (rn.mono sub)).weaken le_rfl (fun _ _ hr => hr.reduce (s.coord_dvd_N _))
    · exact (branch_of_known ((h.mono sub).current_coord (p.naked_factor (p.mem_naked.mpr ⟨win,ha⟩)))).weaken
        p.cost_pos (fun _ _ hr => hr)

theorem occupancy_count (h : p.Slice n k t w s V) {r b : ℕ} (pool : Finset ℕ)
    (mem : ∀ x ∈ V, p.schedule.value s.other x ∈ pool)
    (capacity : ∀ key, occupancy pool (p.schedule.key r (p.schedule.anchorMod r s)) key ≤ b)
    (bare : OneResidue V (p.schedule.value s.other) (p.schedule.anchorMod r s))
    (aux : OneResidue V (p.schedule.value s.other) (p.data.M r))
    (rem : OneResidue V (p.schedule.value s.other) (p.data.G r)) : V.card ≤ b := by
  classical
  by_cases ne : V.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨y,hy⟩ := ne
  let f := p.schedule.value s.other
  let key := p.schedule.key r (p.schedule.anchorMod r s)
  let I := pool.filter fun z => key z=key (f y)
  have labels := (physical_label V f _ rem).mpr aux
  have map : Set.MapsTo f (V : Set Rep) (I : Set ℕ) := by
    intro x hx
    exact mem_filter.mpr ⟨mem x hx,Prod.ext (bare x hx y hy) (labels x hx y hy)⟩
  have inj : Set.InjOn f V := fun x hx y hy eq => p.schedule.value_inj _
    (h.current x hx).valid (h.current y hy).valid eq
  exact (card_le_card_of_injOn f map inj).trans (capacity _)

theorem same_count (h : p.Slice n k t w s V) (same : w = p.blk k)
    (aux : OneResidue V (p.schedule.value s.other) (p.data.modulus w))
    (rem : OneResidue V (p.schedule.value s.other) (p.grid w)) : V.card ≤ p.data.K₀ := by
  subst w
  apply h.occupancy_count (r := k) (p.schedule.history k s.other) _ _ (p.schedule.fixed_anchor h.current) aux rem
  · intro x hx
    exact p.schedule.point_mem_history (h.current x hx).before (h.block x hx)
      ((h.current x hx).valid.mem s.other) _
  · exact (p.schedule.occupied_iff k).mp (p.schedule.occupied k) s.other

theorem factor_pure_cop (k j : ℕ) (s : Side) : (p.schedule.factorMod k s).Coprime (p.schedule.pureMod j s) := by
  cases s
  · exact (p.d_cop_small k).1.pow_right _
  · change (p.e k).Coprime (p.q j)
    rw [p.q_eq]
    exact (p.e_cop_small k).2.pow_right _

theorem previous_count (h : p.Slice n k t w s V) (before : w < p.blk k)
    (extra : OneResidue V (p.schedule.value s.other) (p.schedule.factorMod (p.endStage w) s))
    (aux : OneResidue V (p.schedule.value s.other) (p.data.modulus w))
    (rem : OneResidue V (p.schedule.value s.other) (p.grid w)) : V.card ≤ p.data.K₀+p.data.B₀ := by
  let r := p.endStage w
  have br : p.blk r=w := p.block_last w
  have hr : r ≤ k := by
    by_contra! bad
    have hh := p.clock.block_mono p.period bad.le
    change p.blk k ≤ p.blk r at hh
    omega
  have pure := (p.schedule.fixed_anchor h.current).reduce (show p.schedule.pureMod r s ∣ p.schedule.anchorMod k s by
    rw [p.schedule.anchorMod_eq]
    exact (p.schedule.pure_dvd hr s).trans (dvd_mul_left ..))
  apply h.occupancy_count (r := r) (p.schedule.history r s.other ∪
      (p.schedule.retained r).image (p.schedule.point r s.other))
  · intro x hx
    have le := (p.in_epoch (h.block x hx)).2
    rcases le.lt_or_eq with hj|hj
    · exact mem_union_left _ (p.schedule.point_mem_history hj ((h.block x hx).trans br.symm)
        ((h.current x hx).valid.mem s.other) _)
    · have hmem := (h.current x hx).valid.mem s.other
      change stageAt s.other x=r at hj
      unfold Schedule.value
      rw [hj] at hmem ⊢
      exact mem_union_right _ (mem_image_of_mem _ hmem)
  · exact p.schedule.final_capacity r (p.schedule.occupied r) s.other
  · rw [p.schedule.anchorMod_eq]
    exact extra.combine pure (factor_pure_cop (p := p) r r s)
  · change OneResidue _ _ (p.data.modulus (p.blk r))
    rwa [br]
  · change OneResidue _ _ (p.grid (p.blk r))
    rwa [br]

end Slice
end BoundedRank.Calendar.Parameters
