import Points

/-! Counting through common auxiliary labels and a single transfer boundary. -/

open Finset
namespace BoundedRank
open StageData

/-- Count by certificates. A point can have several certificates. -/
theorem count_cert {α ι : Type*} (T : Finset α) (I : Finset ι) (R : α → ι → Prop)
    {b : ℕ} (cover : ∀ x ∈ T, ∃ i ∈ I, R x i)
    (bound : ∀ i ∈ I, ∀ U ⊆ T, (∀ x ∈ U, R x i) → U.card ≤ b) : T.card ≤ I.card*b := by
  classical
  let P (i : ι) := T.filter (R · i)
  have ht : T ⊆ I.biUnion P := by
    intro x hx
    obtain ⟨i,hi,hr⟩ := cover x hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hr⟩⟩
  calc
    T.card ≤ _ := card_le_card ht
    _ ≤ ∑ i ∈ I, (P i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, b := sum_le_sum fun i hi => bound i hi (P i) (filter_subset ..) fun _ hx => (mem_filter.mp hx).2
    _ = _ := by simp

theorem count_split {α : Type*} (T : Finset α) (p : α → Prop) {b c : ℕ}
    (left : ∀ U ⊆ T, (∀ x ∈ U, p x) → U.card ≤ b)
    (right : ∀ U ⊆ T, (∀ x ∈ U, ¬ p x) → U.card ≤ c) : T.card ≤ b+c := by
  classical
  have h₁ := left (T.filter p) (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)
  have h₂ := right (T.filter (¬p ·)) (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)
  have := card_filter_add_card_filter_not (s := T) p
  omega

/-- A function has a single value throughout a finite class. -/
def ConstantOn {α β : Type*} (T : Finset α) (f : α → β) := ∀ x ∈ T, ∀ y ∈ T, f x = f y

def OneResidue {α : Type*} (T : Finset α) (f : α → ℕ) (m : ℕ) :=
  ∀ x ∈ T, ∀ y ∈ T, f x ≡ f y [MOD m]

theorem OneResidue.mono {α : Type*} {T U : Finset α} {f : α → ℕ} {m : ℕ}
    (h : OneResidue T f m) (sub : U ⊆ T) : OneResidue U f m :=
  fun x hx y hy => h x (sub hx) y (sub hy)

theorem OneResidue.reduce {α : Type*} {T : Finset α} {f : α → ℕ} {a b : ℕ}
    (h : OneResidue T f b) (hd : a ∣ b) : OneResidue T f a := fun x hx y hy => (h x hx y hy).of_dvd hd

theorem OneResidue.combine {α : Type*} {T : Finset α} {f : α → ℕ} {a b : ℕ}
    (ha : OneResidue T f a) (hb : OneResidue T f b) (hc : a.Coprime b) : OneResidue T f (a*b) :=
  fun x hx y hy => (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ha x hx y hy,hb x hx y hy⟩

theorem OneResidue.partner {α : Type*} {T : Finset α} {f g : α → ℕ} {m n : ℕ}
    (hf : OneResidue T f m) (sum : ∀ x ∈ T, f x+g x=n) : OneResidue T g m := by
  intro x hx y hy
  exact (hf x hx y hy).add_left_cancel (congrArg (· % m) ((sum x hx).trans (sum y hy).symm))

theorem OneResidue.zero {α : Type*} {T : Finset α} {f : α → ℕ} {m : ℕ}
    (h : ∀ x ∈ T, m ∣ f x) : OneResidue T f m :=
  fun x hx y hy => (h x hx).modEq_zero_nat.trans (h y hy).zero_modEq_nat

theorem OneResidue.cast {α : Type*} {T : Finset α} {f : α → ℕ} {m : ℕ}
    (h : OneResidue T f m) : ConstantOn T (fun x => (f x : ZMod m)) :=
  fun x hx y hy => (ZMod.natCast_eq_natCast_iff ..).mpr (h x hx y hy)

def shift {R : Type*} [Ring R] (G : ℕ) (s : Fin 3) : R :=
  if s=0 then 0 else if s=1 then G else -(G:R)

def Shifted {m : ℕ} (C : Finset (ZMod m)) (G z : ℕ) : Prop :=
  ∃ s : Fin 3, (z : ZMod m) - shift G s ∈ C

theorem map_shift {R T : Type*} [Ring R] [Ring T] (f : R →+* T) (G : ℕ) (s : Fin 3) :
    f (shift G s) = shift G s := by
  by_cases h : s=0 <;> by_cases h' : s=1 <;> simp [shift,h,h']

/-- Both adjusted labels in one common basis are read using the same
two translations and the same fixed sum of unadjusted labels. -/
theorem count_common {α : Type*} (T : Finset α) {m K b : ℕ} (C : Finset (ZMod m))
    (Go Gn : ℕ) (fo fn : α → ℕ) (z : ZMod m)
    (old : ∀ x ∈ T, Shifted C Go (fo x)) (cur : ∀ x ∈ T, Shifted C Gn (fn x))
    (sum : ∀ x ∈ T, (fo x : ZMod m) + fn x = z)
    (basis : ∀ u, (sumPairs C u).card ≤ K)
    (bound : ∀ U ⊆ T, OneResidue U fo m → OneResidue U fn m → U.card ≤ b) :
    T.card ≤ 9*K*b := by
  classical
  let R (x : α) (s : Fin 3 × Fin 3) :=
    (fo x : ZMod m)-shift Go s.1 ∈ C ∧ (fn x : ZMod m)-shift Gn s.2 ∈ C
  have h := count_cert T (univ : Finset (Fin 3 × Fin 3)) R (b := K*b) (by
    intro x hx
    obtain ⟨i,hi⟩ := old x hx
    obtain ⟨j,hj⟩ := cur x hx
    exact ⟨(i,j),mem_univ _,hi,hj⟩) (by
    intro s _ U sub hU
    let I := sumPairs C (z-shift Go s.1-shift Gn s.2)
    let f (x : α) := ((fo x : ZMod m)-shift Go s.1,(fn x : ZMod m)-shift Gn s.2)
    have hc := count_cert U I (fun x i => f x=i) (b := b) (by
      intro x hx
      refine ⟨f x,mem_sumPairs.mpr ⟨(hU x hx).1,(hU x hx).2,?_⟩,rfl⟩
      dsimp [f]
      linear_combination sum x (sub hx)) (by
      intro i _ V sub' eq
      apply bound V (sub'.trans sub)
      · intro x hx y hy
        apply (ZMod.natCast_eq_natCast_iff ..).mp
        have h' := congrArg Prod.fst ((eq x hx).trans (eq y hy).symm)
        exact sub_left_inj.mp h'
      · intro x hx y hy
        apply (ZMod.natCast_eq_natCast_iff ..).mp
        exact sub_left_inj.mp (congrArg Prod.snd ((eq x hx).trans (eq y hy).symm)))
    exact hc.trans (Nat.mul_le_mul_right b (basis _)))
  simpa [Nat.mul_assoc] using h

namespace Side
def other : Side → Side | .a => .b | .b => .a
@[simp] theorem other_other (s : Side) : s.other.other = s := by cases s <;> rfl
def coord (s : Side) (d e : ℕ) := match s with | .a => d | .b => e
end Side

namespace Schedule
variable (S : Schedule)

def pureMod (k : ℕ) (s : Side) := s.coord (S.p k) (S.q k)
def factorMod (v : ℕ) (s : Side) := s.coord (S.d v) (S.e v)
def anchorMod (k : ℕ) (s : Side) := S.parent k s.other
def anchor (k : ℕ) (s : Side) (t : ℕ) := match s with
  | .a => S.U k + t*(S.P k/4)
  | .b => S.V k

theorem anchorMod_eq (k : ℕ) (s : Side) : S.anchorMod k s = S.factorMod k s * S.pureMod k s := by
  cases s <;> rfl

theorem pure_dvd {j k : ℕ} (hj : j ≤ k) (s : Side) : S.pureMod j s ∣ S.pureMod k s := by
  cases s; exact S.p_dvd hj; exact S.q_dvd hj

theorem factor_dvd_point {k : ℕ} (hk : 1 ≤ k) (s : Side) (i : Digit) :
    S.factorMod k s ∣ S.point k s i := by
  cases s with
  | a =>
    rw [point,S.a_anchor (by omega)]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  | b =>
    rw [point,S.b_anchor]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

theorem point_anchor (k : ℕ) (s : Side) (i : Digit) :
    S.point k s i ≡ S.anchor k s (S.tag k i.1 s) [MOD S.anchorMod k s] := by
  rw [S.point_eq]
  cases s with
  | a =>
    change S.U k + S.P k*S.x k i.1 + S.slot k i.1*(S.P k/4) + (S.P k*S.Q k)*S.lift k i ≡ _ [MOD S.P k]
    rw [Nat.mul_assoc, Nat.add_right_comm (S.U k)]
    simp [anchor,tag]
  | b =>
    change S.V k + S.Q k*i.1 + (S.P k*S.Q k)*S.lift k i ≡ _ [MOD S.Q k]
    rw [Nat.mul_comm (S.P k),Nat.mul_assoc]
    simp [anchor]

def aBase (k x : ℕ) := S.U k + S.P k*x
theorem shifted_point {k : ℕ} {i : Digit} (hi : i ∈ S.candidates k) (s : Side) :
    Shifted (S.C k) (S.G k) (S.floorG k (S.point k s i)) := by
  obtain ⟨hk,_,_,hc,_⟩ := S.mem_candidates.mp hi
  let t := S.x k i.1
  let z₀ := S.aBase k t + S.u k*S.lift k i
  let z := S.point k s i
  have lab₀ : (S.floorG k z₀ : ZMod (S.M k)) = S.u k * (i.2.1 : ZMod (S.M k)) := by
    dsimp [z₀]
    rw [S.floorG_add _ (dvd_mul_of_dvd_left (S.G_dvd_u hk) _)]
    simp only [Nat.cast_add,Nat.cast_mul,lift,tau,ZMod.natCast_zmod_val,ZMod.natCast_self,
      zero_mul,add_zero,t,aBase]
    have unit := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr (S.uM_cop hk))
    linear_combination -(S.floorG k (S.U k + S.P k * S.x k i.1) : ℕ) * unit
  have close : z ≤ z₀+S.G k ∧ z₀ ≤ z+S.G k := by
    have hW := S.coarse_wide hk
    have hP := S.slot_part hk i.1
    have h := S.x_bounds k i.1
    have h₁ := h.1; have h₂ := h.2
    rw [Nat.mul_add_one] at h₂
    have := S.Q_lt_P hk
    cases s <;> dsimp [z,z₀,aBase,t,point,a,b,U,V] <;> omega
  have pos := S.G_pos k
  have h₁ := Nat.div_le_div_right (c := S.G k) close.1
  have h₂ := Nat.div_le_div_right (c := S.G k) close.2
  rw [Nat.add_div_right _ pos] at h₁ h₂
  rcases (show z/S.G k = z₀/S.G k ∨ z/S.G k = z₀/S.G k+1 ∨ z₀/S.G k=z/S.G k+1 by omega) with eq|eq|eq
  · refine ⟨0,?_⟩
    have he : S.floorG k z = S.floorG k z₀ := congrArg (S.G k*·) eq
    change (S.floorG k z : ZMod (S.M k)) - shift (S.G k) 0 ∈ S.C k
    simpa [he,shift,lab₀] using hc
  · refine ⟨1,?_⟩
    have he : S.floorG k z = S.floorG k z₀ + S.G k := by unfold floorG; rw [eq,Nat.mul_add_one]
    change (S.floorG k z : ZMod (S.M k)) - shift (S.G k) 1 ∈ S.C k
    simpa [he,shift,lab₀] using hc
  · refine ⟨2,?_⟩
    have he : S.floorG k z + S.G k = S.floorG k z₀ := by unfold floorG; rw [eq,Nat.mul_add_one]
    change (S.floorG k z : ZMod (S.M k)) - shift (S.G k) 2 ∈ S.C k
    simpa [shift,← Nat.cast_add,he,lab₀] using hc

end Schedule
end BoundedRank

/-! Ordered representations grouped by maximum stage, anchor, and old block. -/

open Finset
namespace BoundedRank
open StageData
namespace Schedule
variable (S : Schedule)

abbrev Raw := ℕ × Digit
abbrev Rep := Raw × Raw

def rawAt (s : Side) (r : Rep) := match s with | .a => r.1 | .b => r.2
def stageAt (s : Side) (r : Rep) := (rawAt s r).1
def digitAt (s : Side) (r : Rep) := (rawAt s r).2
noncomputable def value (s : Side) (r : Rep) := S.point (stageAt s r) s (digitAt s r)

structure Valid (n : ℕ) (r : Rep) : Prop where
  memA : r.1.2 ∈ S.retained r.1.1
  memB : r.2.2 ∈ S.retained r.2.1
  sum : S.a r.1.1 r.1.2 + S.b r.2.1 r.2.2 = n

theorem Valid.mem {S : Schedule} {n r} (h : S.Valid n r) (s : Side) :
    digitAt s r ∈ S.retained (stageAt s r) := by cases s; exact h.memA; exact h.memB

theorem Valid.cand {S : Schedule} {n r} (h : S.Valid n r) (s : Side) :
    digitAt s r ∈ S.candidates (stageAt s r) := (S.mem_retained.mp (h.mem s)).1

theorem Valid.active {S : Schedule} {n r} (h : S.Valid n r) (s : Side) : 1 ≤ stageAt s r :=
  (S.mem_candidates.mp (h.cand s)).1

theorem Valid.total {S : Schedule} {n r} (h : S.Valid n r) (s : Side) :
    S.value s r + S.value s.other r = n := by
  cases s; exact h.sum; exact (Nat.add_comm ..).trans h.sum

theorem value_lo (s : Side) (r : Rep) : S.X (stageAt s r) ≤ S.value s r := by
  cases s; exact (S.point_lo ..).1; exact (S.point_lo ..).2

theorem value_hi {n r} (h : S.Valid n r) (s : Side) : S.value s r ≤ (S.L+5)*S.X (stageAt s r) := by
  cases s; exact (S.point_hi (h.cand .a)).1; exact (S.point_hi (h.cand .b)).2

theorem raw_inj (s : Side) {x y : Raw} (hx : x.2 ∈ S.retained x.1) (hy : y.2 ∈ S.retained y.1)
    (h : S.point x.1 s x.2 = S.point y.1 s y.2) : x = y := by
  let c : S.Code := ⟨x.1,x.2,hx⟩
  let d : S.Code := ⟨y.1,y.2,hy⟩
  have e : c=d := by cases s; exact S.injections.1 h; exact S.injections.2 h
  exact congrArg (fun t : S.Code => (t.1,t.2.val)) e

theorem value_inj {n : ℕ} (s : Side) {r t : Rep} (hr : S.Valid n r) (ht : S.Valid n t)
    (h : S.value s r = S.value s t) : r=t := by
  have hs := hr.total s
  have hs' := ht.total s
  have h' : S.value s.other r = S.value s.other t := by omega
  have h₁ : rawAt s r = rawAt s t := S.raw_inj s (hr.mem s) (ht.mem s) h
  have h₂ : rawAt s.other r = rawAt s.other t := S.raw_inj s.other (hr.mem _) (ht.mem _) h'
  cases s; exact Prod.ext h₁ h₂; exact Prod.ext h₂ h₁

structure Current (n k : ℕ) (s : Side) (tag : ℕ) (r : Rep) : Prop where
  valid : S.Valid n r
  stage : stageAt s r = k
  before : stageAt s.other r < k
  marked : S.tag k (digitAt s r).1 s = tag

theorem fixed_anchor {k n tag : ℕ} {s : Side} {T : Finset Rep}
    (h : ∀ x ∈ T, S.Current n k s tag x) : OneResidue T (S.value s.other) (S.anchorMod k s) := by
  apply OneResidue.partner (f := S.value s) _ (fun x hx => (h x hx).valid.total s)
  have congr (x : Rep) (hx : x ∈ T) : S.value s x ≡ S.anchor k s tag [MOD S.anchorMod k s] := by
    unfold value
    rw [(h x hx).stage,←(h x hx).marked]
    exact S.point_anchor ..
  exact fun x hx y hy => (congr x hx).trans (congr y hy).symm

theorem floor_decomp (r z : ℕ) : S.floorG r z + z % S.G r = z := Nat.div_add_mod ..

theorem same_stage_count (T : Finset Rep) {k n : ℕ}
    (valid : ∀ x ∈ T, S.Valid n x) (st : ∀ x ∈ T, ∀ s, stageAt s x=k) :
    T.card ≤ 2*((S.L+1)*S.sumBound) := by
  classical
  have cand (x : Rep) (hx : x ∈ T) (s : Side) : digitAt s x ∈ S.candidates k :=
    st x hx s ▸ (valid x hx).cand s
  have pt (x : Rep) (hx : x ∈ T) (s : Side) : S.value s x = S.point k s (digitAt s x) := by
    unfold value; rw [st x hx s]
  have upper := count_cert T (range 2) (fun x t => S.tag k (digitAt .a x).1 .a=t)
    (b := S.sumBound*(S.L+1)) (by
      intro x hx
      have hk := (S.mem_candidates.mp (cand x hx .a)).1
      exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le (S.slot_le hk _)),rfl⟩) (by
      intro t _ U sub tagged
      by_cases ne : U.Nonempty
      case neg => simp [not_nonempty_iff_eq_empty.mp ne]
      obtain ⟨x₀,h₀⟩ := ne
      have hk := (S.mem_candidates.mp (cand x₀ (sub h₀) .a)).1
      have tags (s : Side) (x : Rep) (hx : x ∈ U) :
          S.tag k (digitAt s x).1 s = S.tag k (digitAt s x₀).1 s := by
        cases s; exact (tagged x hx).trans (tagged x₀ h₀).symm; rfl
      have anchor (s : Side) : OneResidue U (S.value s) (S.anchorMod k s) := by
        have h (x : Rep) (hx : x ∈ U) := S.point_anchor k s (digitAt s x)
        intro x hx y hy
        rw [pt x (sub hx),pt y (sub hy)]
        exact (h x hx).trans ((tags s x hx).trans (tags s y hy).symm ▸ (h y hy).symm)
      have ys (s : Side) (x : Rep) (hx : x ∈ U) : (digitAt s x).1 = (digitAt s x₀).1 := by
        have res := (anchor s.other).partner (fun x hx => (valid x (sub hx)).total s.other)
        simp only [anchorMod,Side.other_other] at res
        have eq := res x hx x₀ h₀
        rw [pt x (sub hx),pt x₀ (sub h₀)] at eq
        apply S.y_from_res hk (S.mem_candidates.mp (cand x (sub hx) s)).2.1
          (S.mem_candidates.mp (cand x₀ (sub h₀) s)).2.1 s (tags s x hx)
        exact (S.point_res k s _).symm.trans (eq.trans (S.point_res k s _))
      let g (s : Side) (x : Rep) := (S.u k:ZMod (S.M k))*(digitAt s x).2.1
      let I := sumPairs (S.C k) (g .a x₀ + g .b x₀)
      have gl (x : Rep) (hx : x ∈ U) : (g .a x,g .b x) ∈ I := by
        refine mem_sumPairs.mpr ⟨(S.mem_candidates.mp (cand x (sub hx) .a)).2.2.2.1,
          (S.mem_candidates.mp (cand x (sub hx) .b)).2.2.2.1,?_⟩
        have total (r : Rep) (hr : r ∈ U) :
            (S.basePt k (digitAt .a x₀).1 .a + S.basePt k (digitAt .b x₀).1 .b) +
            S.u k*(S.lift k (digitAt .a r) + S.lift k (digitAt .b r)) = n := by
          have h := (valid r (sub hr)).total .a
          change S.value .a r + S.value .b r=n at h
          rw [pt r (sub hr),pt r (sub hr),S.point_eq,S.point_eq,ys .a r hr,ys .b r hr] at h
          nlinarith only [h]
        have hl := Nat.eq_of_mul_eq_mul_left (S.u_pos k)
          (Nat.add_left_cancel ((total x hx).trans (total x₀ h₀).symm))
        unfold lift at hl
        rw [ys .a x hx,ys .b x hx] at hl
        have he := congrArg (fun n : ℕ => (n : ZMod (S.M k))) hl
        simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at he
        dsimp [g]
        linear_combination (S.u k : ZMod (S.M k))*he
      have hc := count_cert U I (fun x ij => (g .a x,g .b x) = ij) (b := S.L+1) (by
        intro x hx; exact ⟨_,gl x hx,rfl⟩) (by
          intro ij _ V sub' cert
          let z (x : Rep) := (digitAt .a x).2.2
          have map : Set.MapsTo z (V : Set Rep) (range (S.L+1) : Finset ℕ) := by
            intro x hx
            exact mem_range.mpr (Nat.lt_succ_of_le (S.mem_candidates.mp (cand x (sub (sub' hx)) .a)).2.2.2.2)
          have inj : (V : Set Rep).InjOn z := by
            intro x hx y hy he
            have vx := sub (sub' hx); have vy := sub (sub' hy)
            have h := congrArg Prod.fst ((cert x hx).trans (cert y hy).symm)
            have gunit := (ZMod.isUnit_iff_coprime ..).mpr (S.uM_cop hk)
            have hc := ((ZMod.natCast_eq_natCast_iff ..).mp (gunit.mul_left_cancel h)).eq_of_lt_of_lt
              (S.mem_candidates.mp (cand x vx .a)).2.2.1 (S.mem_candidates.mp (cand y vy .a)).2.2.1
            have hd : digitAt .a x = digitAt .a y := Prod.ext ((ys .a x (sub' hx)).trans (ys .a y (sub' hy)).symm) (Prod.ext hc he)
            apply S.value_inj .a (valid x vx) (valid y vy)
            rw [pt x vx,pt y vy,hd]
          simpa using card_le_card_of_injOn z map inj)
      exact hc.trans (Nat.mul_le_mul_right _ ((S.sum_spec _ _).2)))
  simpa [Nat.mul_comm] using upper


def maxStage (r : Rep) := max r.1.1 r.2.1

theorem stage_count (T : Finset Rep) {k n : ℕ}
    (valid : ∀ x ∈ T, S.Valid n x) (fixed : ∀ x ∈ T, maxStage x=k)
    {mixedBudget : ℕ}
    (mixed : ∀ (V : Finset Rep) (c : Side) (t : ℕ), (∀ x ∈ V, S.Current n k c t x) →
      V.card ≤ mixedBudget) : T.card ≤ 2*((S.L+1)*S.sumBound) + 3*mixedBudget := by
  classical
  apply count_split T (fun x => x.1.1=x.2.1)
  · intro U sub heq
    apply S.same_stage_count U (fun x hx => valid x (sub hx))
    intro x hx s
    have h := fixed x (sub hx)
    simp only [maxStage,heq x hx,max_self] at h
    cases s
    · exact (heq x hx).trans h
    · exact h
  · intro U sub hdiff
    let classes : Finset (Side × ℕ) := {(.a,0),(.a,1),(.b,0)}
    have card : classes.card=3 := by decide
    have h := count_cert U classes (fun x c => S.Current n k c.1 c.2 x) (b := mixedBudget) (by
      intro x hx
      have v := valid x (sub hx)
      have m := fixed x (sub hx)
      have h' := hdiff x hx
      unfold maxStage at m
      rcases lt_or_gt_of_ne h' with h|h
      · rw [Nat.max_eq_right h.le] at m
        exact ⟨(.b,0),by simp [classes],v,m,h.trans_eq m,rfl⟩
      · rw [Nat.max_eq_left h.le] at m
        have hslot := S.slot_le (v.active .a) (digitAt .a x).1
        change S.slot x.1.1 (digitAt .a x).1 ≤ 1 at hslot
        rw [m] at hslot
        let tag := S.slot k (digitAt .a x).1
        have he : tag=0 ∨ tag=1 := by dsimp [tag]; omega
        exact ⟨(.a,tag),by rcases he with e|e <;> simp [classes,e],v,m,h.trans_eq m,rfl⟩) (by
      intro c _ V _ hc
      exact mixed V c.1 c.2 hc)
    rwa [card] at h

noncomputable def maxStages (n : ℕ) :=
  (range (n+1)).filter (fun k => S.X k ≤ n ∧ n ≤ 2*(S.L+5)*S.X k)

theorem maxStages_bound (n : ℕ) : (S.maxStages n).card ≤ 2*(S.L+5)+1 := by
  classical
  by_cases ne : (S.maxStages n).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  let j := (S.maxStages n).min' ne
  have hj : j ∈ S.maxStages n := (S.maxStages n).min'_mem ne
  have grow (t : ℕ) : (t+1)*S.X j ≤ S.X (j+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have a := S.X_growth (j+t)
      have b := S.X_strict.monotone (Nat.le_add_right j t)
      rw [Nat.add_mul,one_mul,← Nat.add_assoc j t 1]
      omega
  have sub : S.maxStages n ⊆ Icc j (j+2*(S.L+5)) := by
    intro k hk
    refine mem_Icc.mpr ⟨min'_le _ _ hk,?_⟩
    have h := grow (k-j)
    have hjk : j ≤ k := min'_le _ _ hk
    rw [Nat.add_sub_of_le hjk] at h
    have lim := ((h.trans (mem_filter.mp hk).2.1).trans (mem_filter.mp hj).2.2)
    have := Nat.le_of_mul_le_mul_right lim (S.X_pos j)
    omega
  exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)

theorem mem_maxStages {r : Rep} {n : ℕ} (h : S.Valid n r) : maxStage r ∈ S.maxStages n := by
  let k := maxStage r
  have hA : stageAt .a r ≤ k := le_max_left ..
  have hB : stageAt .b r ≤ k := le_max_right ..
  have hs := h.total .a
  change S.value .a r + S.value .b r = n at hs
  have h₁ := (S.value_hi h .a).trans (Nat.mul_le_mul_left (S.L+5) (S.X_strict.monotone hA))
  have h₂ := (S.value_hi h .b).trans (Nat.mul_le_mul_left (S.L+5) (S.X_strict.monotone hB))
  have hi : n ≤ 2*(S.L+5)*S.X k := by nlinarith only [hs,h₁,h₂]
  have hlo : S.X k ≤ n := by
    rcases le_total r.1.1 r.2.1 with hab|hba
    · have he : k = stageAt .b r := Nat.max_eq_right hab
      rw [he]
      have := S.value_lo .b r; omega
    · have he : k = stageAt .a r := Nat.max_eq_left hba
      rw [he]
      have := S.value_lo .a r; omega
  have hk : k ≤ S.X k := S.X_strict.id_le _
  exact mem_filter.mpr ⟨mem_range.mpr (by change k < n+1; omega),hlo,hi⟩

/-- All pairs of retained codes that could take part in representations of n. -/
noncomputable def codesTo (n : ℕ) : Finset Raw :=
  (range (n+1)).biUnion fun k => (S.retained k).image (k,·)

noncomputable def representations (n : ℕ) : Finset Rep := by
  classical
  exact (S.codesTo n ×ˢ S.codesTo n).filter (S.Valid n)

theorem representation_bound {mixedBudget : ℕ}
    (mixed : ∀ (V : Finset Rep) (n k : ℕ) (s : Side) (t : ℕ),
      (∀ x ∈ V, S.Current n k s t x) → V.card ≤ mixedBudget) (n : ℕ) :
    (pairsE S.A S.B n).card ≤ (2*(S.L+5)+1) * (2*((S.L+1)*S.sumBound) + 3*mixedBudget) := by
  classical
  let T := S.representations n
  have valid (x : Rep) (hx : x ∈ T) : S.Valid n x := (mem_filter.mp hx).2
  have count := count_cert T (S.maxStages n) (fun x k => maxStage x=k) (b := 2*((S.L+1)*S.sumBound) + 3*mixedBudget)
    (fun x hx => ⟨_,S.mem_maxStages (valid x hx),rfl⟩)
    (fun _ _ U sub eq => S.stage_count U (fun x hx => valid x (sub hx)) eq (fun V c t h => mixed V _ _ c t h))
  let values (x : Rep) := (S.value .a x,S.value .b x)
  have sub : pairsE S.A S.B n ⊆ T.image values := by
    rintro ⟨a,b⟩ h
    obtain ⟨⟨⟨j,i,hi⟩,rfl⟩,⟨⟨k,d,hd⟩,rfl⟩,hs⟩ := (show (a,b) ∈ pairsE S.A S.B n ↔ a ∈ S.A ∧ b ∈ S.B ∧ a+b=n by
      simp [pairsE,and_left_comm,and_comm]).mp h
    let x : Rep := ((j,i),(k,d))
    have hv : S.Valid n x := ⟨hi,hd,hs⟩
    have hmax := S.mem_maxStages hv
    have hmn := mem_range.mp (mem_filter.mp hmax).1
    change max j k < n+1 at hmn
    have memCode {k' : ℕ} {i' : Digit} (hk' : k' < n+1) (hi' : i' ∈ S.retained k') :
        (k',i') ∈ S.codesTo n :=
      mem_biUnion.mpr ⟨k',mem_range.mpr hk',mem_image_of_mem (k',·) hi'⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_product.mpr ⟨memCode (by omega) hi,memCode (by omega) hd⟩,hv⟩,rfl⟩
  calc
    _ ≤ (T.image values).card := card_le_card sub
    _ ≤ T.card := card_image_le
    _ ≤ _ := count
    _ ≤ _ := Nat.mul_le_mul_right _ (S.maxStages_bound _)

end Schedule
end BoundedRank
