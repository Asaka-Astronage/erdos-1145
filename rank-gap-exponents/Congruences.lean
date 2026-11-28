import LongDistance

open Finset
namespace BoundedRank.Calendar.Parameters
open Schedule
variable (p : Parameters)

theorem opposite_cop (j k : ℕ) (s : Side) :
    (p.schedule.anchorMod j s).Coprime (p.schedule.anchorMod k s.other) := by
  cases s
  · exact p.PQ_cop_all .. 
  · exact (p.PQ_cop_all ..).symm

theorem factor_dvd_anchor (k : ℕ) (s : Side) : p.schedule.factorMod k s ∣ p.schedule.anchorMod k s := by
  rw [p.schedule.anchorMod_eq]
  exact dvd_mul_right ..
theorem pure_dvd_anchor (k : ℕ) (s : Side) : p.schedule.pureMod k s ∣ p.schedule.anchorMod k s := by
  rw [p.schedule.anchorMod_eq]
  exact dvd_mul_left ..
theorem anchor_dvd_u (k : ℕ) (s : Side) : p.schedule.anchorMod k s ∣ p.data.u k := by
  cases s; exact dvd_mul_right ..; exact dvd_mul_left ..
theorem anchor_nested {j k : ℕ} (le : j ≤ k) (eq : p.blk j=p.blk k) (s : Side) :
    p.schedule.anchorMod j s ∣ p.schedule.anchorMod k s := by
  have h := p.naked_divides le (p.same_index eq)
  cases s
  · exact Nat.mul_dvd_mul h.1 (p.schedule.p_dvd le)
  · exact Nat.mul_dvd_mul h.2 (p.schedule.q_dvd le)

/-- Clearing the denominators simultaneously avoids any special treatment
of the first stage of the initial interval. -/
theorem anchor_dvd_twelve {k : ℕ} (hk : 1 ≤ k) (s : Side) (i : Digit) :
    p.schedule.anchorMod k s ∣ 12*p.schedule.point k s i := by
  let S := p.schedule
  cases s with
  | a =>
    change S.P k ∣ 12*S.a k i
    rw [S.a_anchor hk]
    have e := Nat.div_mul_cancel (S.four_dvd_p hk)
    refine ⟨3*(4*(S.M k*S.Q k + S.x k i.1 + S.Q k*S.lift k i) + 2 + S.slot k i.1),?_⟩
    unfold StageData.P aQuot
    conv_rhs => rw [← e]
    ring
  | b =>
    change S.Q k ∣ 12*S.b k i
    rw [S.b_anchor]
    have e := Nat.div_mul_cancel (S.three_dvd_q k)
    refine ⟨4*(3*(S.M k*S.P k + i.1 + S.P k*S.lift k i) + 1),?_⟩
    unfold StageData.Q bQuot
    conv_rhs => rw [← e]
    ring

theorem modulus_cop_pure (w k : ℕ) (s : Side) : (p.data.modulus w).Coprime (p.schedule.pureMod k s) := by
  rw [p.modulus_eq]
  apply Nat.coprime_prod_left_iff.mpr
  intro x _
  cases s
  · exact ((p.D_cop_small x _).1.mul_left (p.E_cop_small x _).1).pow_right _
  · change (p.full x).Coprime (p.q k)
    rw [p.q_eq]
    exact ((p.D_cop_small x _).2.mul_left (p.E_cop_small x _).2).pow_right _

theorem modulus_cop_anchor {j w : ℕ} (hb : p.blk j=w) (s : Side) :
    (p.data.modulus w).Coprime (p.schedule.anchorMod j s) := by
  subst w
  exact Nat.Coprime.of_dvd_right (p.anchor_dvd_u ..) (p.aux_coprime j).symm

theorem scaled_residue {α : Type*} {V : Finset α} {f : α → ℕ} {m : ℕ} (h : OneResidue V f m) :
    OneResidue V (fun x => 12*f x) m := fun x hx y hy => (h x hx y hy).mul_left 12

theorem at_most_one {n k t : ℕ} {s : Side} {V : Finset Rep} (h : ∀ x ∈ V, p.schedule.Current n k s t x)
    {c m : ℕ} (hc : 0 < c) (res : OneResidue V (fun x => c*p.schedule.value s.other x) m)
    (lt : ∀ x ∈ V, c*p.schedule.value s.other x < m) : V.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  apply p.schedule.value_inj _ (h x hx).valid (h y hy).valid
  exact Nat.eq_of_mul_eq_mul_left hc ((res x hx y hy).eq_of_lt_of_lt (lt x hx) (lt y hy))

theorem tiny_count {n k t : ℕ} {s : Side} (V : Finset Rep) (h : ∀ x ∈ V, p.schedule.Current n k s t x)
    (tiny : ∀ x ∈ V, p.index (stageAt s.other x)+p.reach < p.index k) : V.card ≤ 1 := by
  apply p.at_most_one h (c := 1) (m := p.schedule.anchorMod k s) (by decide)
  · simpa only [one_mul] using p.schedule.fixed_anchor h
  · intro x hx
    rw [one_mul]
    exact ((p.schedule.value_hi (h x hx).valid _).trans_lt (p.tiny_separation (tiny x hx) s))

namespace Slice
variable {p : Parameters} {n k t w : ℕ} {s : Side} {V : Finset Rep}

theorem old_zero (h : p.Slice n k t w s V) : OneResidue V (fun x => 12*p.schedule.value s.other x)
    (p.schedule.anchorMod (p.firstStage w) s.other) := by
  apply OneResidue.zero
  intro x hx
  have j := h.block x hx
  exact (p.anchor_nested (p.in_epoch j).1 ((p.block_first w).trans j.symm) _).trans
    (p.anchor_dvd_twelve ((h.current x hx).valid.active s.other) _ _)

theorem old_upper (h : p.Slice n k t w s V) (x : Rep) (hx : x ∈ V) :
    12*p.schedule.value s.other x ≤ 12*(p.data.L+5)*p.data.X (p.endStage w) := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 12 (((p.schedule.value_hi (h.current x hx).valid _).trans
    (Nat.mul_le_mul_left _ (p.schedule.X_strict.monotone (p.in_epoch (h.block x hx)).2))))

theorem far_count (h : p.Slice n k t w s V) (far : p.absoluteIndex w+p.gridAge < p.index k) :
    V.card ≤ 1 := by
  apply p.at_most_one h.current (c := 12) (by decide)
    ((scaled_residue (p.schedule.fixed_anchor h.current)).combine h.old_zero (p.opposite_cop ..))
  exact fun x hx => (h.old_upper x hx).trans_lt (p.far_separation far s)

theorem long_count (h : p.Slice n k t w s V)
    (near : p.index k-p.gridAge ≤ p.absoluteIndex w) (long : p.absoluteIndex w+p.waitAge ≤ p.index k)
    (aux : OneResidue V (p.schedule.value s.other) (p.data.modulus w))
    (read : OneResidue V (p.schedule.value s.other) (p.readMod k w s)) : V.card ≤ 1 := by
  let l := p.firstStage w
  let d := p.endStage w
  have readEnd := p.read_dvd_end k w s
  have rd := readEnd.trans (p.factor_dvd_anchor d s)
  have cop₁ := Nat.Coprime.of_dvd_right rd (p.modulus_cop_anchor (p.block_last w) s)
  have cop₂ := (p.modulus_cop_pure w k s).mul_left
    (Nat.Coprime.of_dvd_left readEnd (factor_pure_cop (p := p) d k s))
  have cop₃ := ((p.modulus_cop_anchor (p.block_first w) s.other).mul_left
    (Nat.Coprime.of_dvd_left rd (p.opposite_cop d l s))).mul_left
    (Nat.Coprime.of_dvd_left (p.pure_dvd_anchor k s) (p.opposite_cop k l s))
  have pure := (p.schedule.fixed_anchor h.current).reduce (p.pure_dvd_anchor k s)
  have res := (scaled_residue ((aux.combine read cop₁).combine pure cop₂)).combine h.old_zero cop₃
  apply p.at_most_one h.current (c := 12) (m := p.separatingMod k w s) (by decide) res
  exact fun x hx => (h.old_upper x hx).trans_lt (p.separation_long near long s)

end Slice
end BoundedRank.Calendar.Parameters
