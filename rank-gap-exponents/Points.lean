import Schedule

/-! Candidate digits, the recursive selection, and recovery of the code from either endpoint. -/

open Filter Finset
open scoped Pointwise

namespace BoundedRank
open StageData
namespace Schedule

variable (S : Schedule)

/-- A code (y,c,z) before safety tests. Its partner in A is fixed already. -/
abbrev Digit := ℕ × ℕ × ℕ
def x (k y : ℕ) := S.Q k * y / S.P k
def firstY (k x : ℕ) := (S.P k * x + S.Q k - 1) / S.Q k
def slot (k y : ℕ) := y - S.firstY k (S.x k y)
def U (k : ℕ) := S.X k + S.P k / 2
def V (k : ℕ) := S.X k + S.Q k / 3
def floorG (k z : ℕ) := S.G k * (z / S.G k)
noncomputable def tau (k x : ℕ) : ℕ :=
  ((-(S.u k : ZMod (S.M k))⁻¹) * (S.floorG k (S.U k + S.P k*x) : ℕ)).val
noncomputable def lift (k : ℕ) (i : Digit) :=
  i.2.1 + S.tau k (S.x k i.1) + S.M k * i.2.2
noncomputable def a (k : ℕ) (i : Digit) :=
  S.U k + S.P k*S.x k i.1 + S.u k*S.lift k i + S.slot k i.1 * (S.P k/4)
noncomputable def b (k : ℕ) (i : Digit) :=
  S.V k + S.Q k*i.1 + S.u k*S.lift k i
noncomputable def candidates (k : ℕ) : Finset Digit := by
  classical
  exact if 1 ≤ k then
    range (S.P k) ×ˢ ((range (S.M k)).filter
      (fun c : ℕ => (S.u k : ZMod (S.M k)) * c ∈ S.C k) ×ˢ range (S.L+1))
  else ∅

/-- Labels as natural representatives, for comparing keys within one S.block. -/
def label (k z : ℕ) := S.floorG k z % S.M k
def key (k m z : ℕ) := (z % m, S.label k z)
def childA (k : ℕ) := if S.block (k+1) = S.block k then S.Q (k+1) else 9*S.Q k
def childB (k : ℕ) := if S.block (k+1) = S.block k then S.P (k+1) else 8*S.P k
def occupancy (T : Finset ℕ) (key : ℕ → ℕ × ℕ) (r : ℕ × ℕ) :=
  (T.filter fun z => key z = r).card
def Safe (T : Finset ℕ) (key : ℕ → ℕ × ℕ) (z : ℕ) :=
  occupancy T key (key z) ≤ S.K₀ - S.B₀

noncomputable def select (k : ℕ) (T : Finset ℕ × Finset ℕ) : Finset Digit := by
  classical
  exact (S.candidates k).filter fun i =>
    S.Safe T.1 (S.key k (S.childA k)) (S.a k i) ∧
    S.Safe T.2 (S.key k (S.childB k)) (S.b k i)

/-- Old points in the current S.block immediately before stage k. -/
noncomputable def old : ℕ → Finset ℕ × Finset ℕ
  | 0 => (∅,∅)
  | k+1 =>
    if S.block (k+1) = S.block k then
      let T := old k
      let I := S.select k T
      (T.1 ∪ I.image (S.a k), T.2 ∪ I.image (S.b k))
    else (∅,∅)

noncomputable def retained (k : ℕ) := S.select k (S.old k)
abbrev Code := (k : ℕ) × {i : Digit // i ∈ S.retained k}
noncomputable def valA (c : S.Code) : ℕ := S.a c.1 c.2.val
noncomputable def valB (c : S.Code) : ℕ := S.b c.1 c.2.val
noncomputable def A : Set ℕ := Set.range S.valA
noncomputable def B : Set ℕ := Set.range S.valB

def Occupied (k : ℕ) : Prop :=
  (∀ r, occupancy (S.old k).1 (S.key k (S.Q k)) r ≤ S.K₀) ∧
  (∀ r, occupancy (S.old k).2 (S.key k (S.P k)) r ≤ S.K₀)

theorem mem_candidates {k : ℕ} {i : Digit} : i ∈ S.candidates k ↔
    1 ≤ k ∧ i.1 < S.P k ∧ i.2.1 < S.M k ∧
    (S.u k : ZMod (S.M k)) * i.2.1 ∈ S.C k ∧ i.2.2 ≤ S.L := by
  classical
  by_cases hk : 1 ≤ k <;> simp [candidates,hk,and_assoc]

theorem mem_retained {k : ℕ} {i : Digit} : i ∈ S.retained k ↔
    i ∈ S.candidates k ∧ S.Safe (S.old k).1 (S.key k (S.childA k)) (S.a k i) ∧
    S.Safe (S.old k).2 (S.key k (S.childB k)) (S.b k i) := by
  classical
  simp [retained, select]

theorem x_bounds (k y : ℕ) :
    S.P k * S.x k y ≤ S.Q k*y ∧ S.Q k*y < S.P k * (S.x k y + 1) := by
  have := Nat.mod_add_div (S.Q k*y) (S.P k)
  have := Nat.mod_lt (S.Q k*y) (S.P_pos k)
  unfold x
  rw [Nat.mul_add_one]
  omega

theorem x_lt {k y : ℕ} (hy : y < S.P k) : S.x k y < S.Q k := by
  apply (Nat.div_lt_iff_lt_mul (S.P_pos _)).mpr
  exact Nat.mul_lt_mul_of_pos_left hy (S.Q_pos _)

theorem firstY_bounds (k x : ℕ) :
    S.P k*x ≤ S.Q k*S.firstY k x ∧ S.Q k*S.firstY k x < S.P k*x+S.Q k := by
  have hp := S.Q_pos k
  have := Nat.mod_add_div (S.P k*x+S.Q k-1) (S.Q k)
  have := Nat.mod_lt (S.P k*x+S.Q k-1) hp
  unfold firstY
  omega

theorem firstY_lt {k x : ℕ} (hk : 1 ≤ k) (hx : x < S.Q k) : S.firstY k x < S.P k := by
  have hp := S.Q_lt_P hk
  have h := (S.firstY_bounds k x).2
  have hh := Nat.mul_le_mul_left (S.P k) (show x+1 ≤ S.Q k from hx)
  rw [Nat.mul_add_one] at hh
  exact Nat.lt_of_mul_lt_mul_left (by nlinarith only [hh,h,hp] : S.Q k * _ < S.Q k * S.P k)

theorem x_firstY {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : S.x k (S.firstY k r) = r := by
  have h₁ := S.firstY_bounds k r
  have h₂ := S.Q_lt_P hk
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (S.P_pos _)).mpr
    nlinarith only [h₁.2,h₂]
  · apply (Nat.le_div_iff_mul_le (S.P_pos _)).mpr
    simpa [Nat.mul_comm] using h₁.1

theorem firstY_le (k y : ℕ) : S.firstY k (S.x k y) ≤ y := by
  have h := (S.x_bounds k y).1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (S.Q_pos _)).mpr
  have := S.Q_pos k
  rw [Nat.succ_mul, Nat.mul_comm y]
  omega

theorem slot_le {k : ℕ} (hk : 1 ≤ k) (y : ℕ) : S.slot k y ≤ 1 := by
  have ha := (S.x_bounds k y).2
  have hb := (S.firstY_bounds k (S.x k y)).1
  have hc := S.P_lt_twoQ hk
  unfold slot
  by_contra! h
  have hi : S.firstY k (S.x k y)+2 ≤ y := by omega
  have hm := Nat.mul_le_mul_left (S.Q k) hi
  rw [Nat.mul_add_one] at ha
  rw [Nat.mul_add] at hm
  omega

theorem slot_firstY {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : S.slot k (S.firstY k r) = 0 := by
  simp [slot,S.x_firstY hk r]

theorem slot_part {k : ℕ} (hk : 1 ≤ k) (y : ℕ) :
    S.slot k y * (S.P k/4) ≤ S.P k / 4 := by
  simpa using Nat.mul_le_mul_right (S.P k/4) (S.slot_le hk y)

theorem point_lo (k : ℕ) (i : Digit) : S.X k ≤ S.a k i ∧ S.X k ≤ S.b k i := by
  unfold a b U V; omega

theorem point_dist {k : ℕ} (hk : 1 ≤ k) (i : Digit) :
    S.a k i ≤ S.b k i + 2*S.P k ∧ S.b k i ≤ S.a k i + 2*S.P k := by
  have h := S.x_bounds k i.1
  have h₁ := h.1
  have h₂ := h.2
  rw [Nat.mul_add_one] at h₂
  have := S.Q_lt_P hk
  have := S.slot_part hk i.1
  unfold a b U V
  omega

theorem tau_lt (k x : ℕ) : S.tau k x < S.M k := ZMod.val_lt _

theorem lift_lt {k : ℕ} {i : Digit} (hi : i ∈ S.candidates k) : S.lift k i < (S.L+2)*S.M k := by
  obtain ⟨_,_,hc,_,hz⟩ := S.mem_candidates.mp hi
  have ht := S.tau_lt k (S.x k i.1)
  have hm := Nat.mul_le_mul_left (S.M k) hz
  unfold lift
  nlinarith only [hc,ht,hm]

theorem point_hi {k : ℕ} {i : Digit} (hi : i ∈ S.candidates k) :
    S.a k i ≤ (S.L+5)*S.X k ∧ S.b k i ≤ (S.L+5)*S.X k := by
  obtain ⟨hk,hy,_,_,_⟩ := S.mem_candidates.mp hi
  have hP := S.P_pos k
  have hQ := S.Q_pos k
  have hPQ := S.Q_lt_P hk
  have hA := Nat.mul_le_mul_left (S.P k) (show S.x k i.1+1 ≤ S.Q k from S.x_lt hy)
  have hB := Nat.mul_le_mul_left (S.Q k) (show i.1+1 ≤ S.P k from hy)
  rw [Nat.mul_add_one] at hA hB
  have hslot := S.slot_part hk i.1
  have ht := Nat.mul_le_mul_left (S.u k) (S.lift_lt hi).le
  have hx : S.u k ≤ S.X k := Nat.le_mul_of_pos_left _ (S.M_pos k)
  have haut : S.P k*S.x k i.1 + S.P k/2 + S.slot k i.1*(S.P k/4) ≤ S.u k := by
    unfold u; omega
  have hbut : S.Q k*i.1 + S.Q k/3 ≤ S.u k := by unfold u; rw [Nat.mul_comm (S.P k)]; omega
  unfold a b U V
  have ht' : S.u k*S.lift k i ≤ (S.L+2)*S.X k := by
    calc
      _ ≤ S.u k * ((S.L+2)*S.M k) := ht
      _ = _ := by unfold X; ring
  constructor <;> nlinarith only [haut,hbut,ht',hx,Nat.zero_le (S.X k)]

private theorem radix_inj {d n m r s : ℕ} (hr : r < d) (hs : s < d)
    (h : d*n+r = d*m+s) : r = s ∧ n = m := by
  have e := congrArg (· % d) h
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at e
  exact ⟨e,Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)⟩

theorem decode_lift {k : ℕ} {i j : Digit} (hi : i ∈ S.candidates k) (hj : j ∈ S.candidates k)
    (hy : i.1 = j.1) (hl : S.lift k i = S.lift k j) : i = j := by
  have ht : S.tau k (S.x k i.1) = S.tau k (S.x k j.1) := by rw [hy]
  unfold lift at hl
  have hh := radix_inj (S.mem_candidates.mp hi).2.2.1 (S.mem_candidates.mp hj).2.2.1
    (n := i.2.2) (m := j.2.2) (by omega)
  exact Prod.ext hy (Prod.ext hh.1 hh.2)

theorem b_inj {k : ℕ} : Set.InjOn (S.b k) (S.candidates k) := by
  intro i hi j hj eq
  have norm (r : Digit) : S.b k r = S.V k + S.Q k*(S.P k*S.lift k r + r.1) := by
    unfold b u; ring
  rw [norm,norm] at eq
  have h := Nat.eq_of_mul_eq_mul_left (S.Q_pos k) (Nat.add_left_cancel eq)
  have hh := radix_inj (S.mem_candidates.mp hi).2.1 (S.mem_candidates.mp hj).2.1 h
  exact S.decode_lift hi hj hh.1 hh.2

theorem a_inj {k : ℕ} : Set.InjOn (S.a k) (S.candidates k) := by
  intro i hi j hj eq
  have ⟨hk,hyi,_⟩ := S.mem_candidates.mp hi
  have ⟨_,hyj,_⟩ := S.mem_candidates.mp hj
  have hpos := S.P_pos k
  have d4 := Nat.mul_div_cancel' (S.four_dvd_P (show 0 < k by omega))
  have norm (r : Digit) : S.a k r = S.U k +
      (S.P k*(S.Q k*S.lift k r + S.x k r.1) + S.slot k r.1*(S.P k/4)) := by
    unfold a u; ring
  rw [norm,norm] at eq
  have hi' := S.slot_part hk i.1
  have hj' := S.slot_part hk j.1
  have hh := radix_inj (by omega : S.slot k i.1 * (S.P k/4) < S.P k)
    (by omega : S.slot k j.1 * (S.P k/4) < S.P k) (Nat.add_left_cancel eq)
  have hs := Nat.eq_of_mul_eq_mul_right (by omega : 0 < S.P k/4) hh.1
  obtain ⟨hx,hl⟩ := radix_inj (S.x_lt hyi) (S.x_lt hyj) hh.2
  apply S.decode_lift hi hj _ hl
  have e := congrArg (S.firstY k) hx
  have := S.firstY_le k i.1
  have := S.firstY_le k j.1
  unfold slot at hs
  omega


noncomputable def aQuot (k : ℕ) (i : Digit) :=
  S.d k * (4*(S.M k*S.Q k + S.x k i.1 + S.Q k*S.lift k i) + 2 + S.slot k i.1)


noncomputable def bQuot (k : ℕ) (i : Digit) :=
  S.e k * (3*(S.M k*S.P k + i.1 + S.P k*S.lift k i) + 1)

theorem a_anchor {k : ℕ} (hk : 0 < k) (i : Digit) : S.a k i = S.p k/4 * S.aQuot k i := by
  let t := S.p k/4
  have ht : 4*t = S.p k := Nat.mul_div_cancel' (S.four_dvd_p hk)
  have hp : S.P k = 4*(S.d k*t) := by unfold P; rw [← ht]; ring
  have half : S.P k/2 = 2*(S.d k*t) := by rw [hp,show 4 = 2*2 by decide,Nat.mul_assoc]; simp
  have fourth : S.P k/4 = S.d k*t := by rw [hp]; simp
  change S.a k i = t * S.aQuot k i
  unfold a U X u aQuot
  rw [half,fourth,hp]
  ring

theorem b_anchor (k : ℕ) (i : Digit) : S.b k i = S.q k/3 * S.bQuot k i := by
  let t := S.q k/3
  have ht : 3*t = S.q k := Nat.mul_div_cancel' (S.three_dvd_q k)
  have hq : S.Q k = 3*(S.e k*t) := by unfold Q; rw [← ht]; ring
  have third : S.Q k/3 = S.e k*t := by rw [hq]; simp
  change S.b k i = t * S.bQuot k i
  unfold b V X u bQuot
  rw [third,hq]
  ring

theorem p_not_dvd_a {k : ℕ} (hk : 1 ≤ k) (i : Digit) : ¬ S.p k ∣ S.a k i := by
  have h4 := Nat.div_mul_cancel (S.four_dvd_p (show 0 < k by omega))
  have hp := S.p_pos k
  intro h
  have h' : S.p k / 4 * 4 ∣ S.p k / 4 * S.aQuot k i := by
    simpa only [h4, ← S.a_anchor (show 0 < k by omega)] using h
  have hh := (Nat.mul_dvd_mul_iff_left (show 0 < S.p k/4 by omega)).mp h'
  have cop : Nat.Coprime 4 (S.d k) := (S.d_odd _).coprime_two_left.pow_left 2
  have hf := cop.dvd_of_dvd_mul_left hh
  have hs := S.slot_le hk i.1
  omega

theorem q_not_dvd_b (k : ℕ) (i : Digit) : ¬ S.q k ∣ S.b k i := by
  have h3 := Nat.div_mul_cancel (S.three_dvd_q k)
  have hp := S.q_pos k
  intro h
  have h' : S.q k / 3 * 3 ∣ S.q k / 3 * S.bQuot k i := by
    simpa only [h3, ← S.b_anchor] using h
  have hh := (Nat.mul_dvd_mul_iff_left (show 0 < S.q k/3 by omega)).mp h'
  have hf := (S.e_three _).symm.dvd_of_dvd_mul_left hh
  omega

theorem p_dvd_later_a {j k : ℕ} (hj : j < k) (i : Digit) : S.p j ∣ S.a k i := by
  rw [S.a_anchor (by omega)]
  apply dvd_mul_of_dvd_left
  apply (Nat.dvd_div_iff_mul_dvd (S.four_dvd_p (by omega))).mpr
  exact (Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) (S.p j)).trans (S.p_later hj)

theorem q_dvd_later_b {j k : ℕ} (hj : j < k) (i : Digit) : S.q j ∣ S.b k i := by
  rw [S.b_anchor]
  exact dvd_mul_of_dvd_left ((Nat.dvd_div_iff_mul_dvd (S.three_dvd_q k)).mpr (S.q_later hj)) _

theorem injections : Function.Injective S.valA ∧ Function.Injective S.valB := by
  constructor
  · rintro ⟨j,⟨i,hi⟩⟩ ⟨k,⟨r,hr⟩⟩ h
    change S.a j i = S.a k r at h
    have hi' := (S.mem_retained.mp hi).1
    have hr' := (S.mem_retained.mp hr).1
    rcases lt_trichotomy j k with hj|hj|hj
    · exact False.elim (S.p_not_dvd_a (S.mem_candidates.mp hi').1 i (h ▸ S.p_dvd_later_a hj r))
    · subst k
      have he := S.a_inj hi' hr' h
      subst r
      rfl
    · exact False.elim (S.p_not_dvd_a (S.mem_candidates.mp hr').1 r (h ▸ S.p_dvd_later_a hj i))
  · rintro ⟨j,⟨i,hi⟩⟩ ⟨k,⟨r,hr⟩⟩ h
    change S.b j i = S.b k r at h
    rcases lt_trichotomy j k with hj|hj|hj
    · exact False.elim (S.q_not_dvd_b j i (h ▸ S.q_dvd_later_b hj r))
    · subst k
      have he := S.b_inj (S.mem_retained.mp hi).1 (S.mem_retained.mp hr).1 h
      subst r
      rfl
    · exact False.elim (S.q_not_dvd_b k r (h ▸ S.q_dvd_later_b hj i))

end Schedule
end BoundedRank

/-! Occupancy of parent and child keys, and simultaneous safety of four endpoints. -/

open Finset
namespace BoundedRank
open StageData

inductive Side where
  | a | b
  deriving DecidableEq

namespace Schedule
variable (S : Schedule)

noncomputable def point (k : ℕ) : Side → Digit → ℕ
  | .a => S.a k
  | .b => S.b k

def parent (k : ℕ) : Side → ℕ
  | .a => S.Q k
  | .b => S.P k

def child (k : ℕ) : Side → ℕ
  | .a => S.childA k
  | .b => S.childB k

def basePt (k : ℕ) (y : ℕ) : Side → ℕ
  | .a => S.U k + S.P k*S.x k y + S.slot k y*(S.P k/4)
  | .b => S.V k + S.Q k*y

def tag (k : ℕ) (y : ℕ) : Side → ℕ
  | .a => S.slot k y
  | .b => 0

noncomputable def history (k : ℕ) : Side → Finset ℕ
  | .a => (S.old k).1
  | .b => (S.old k).2

theorem point_eq (k : ℕ) (i : Digit) (s : Side) :
    S.point k s i = S.basePt k i.1 s + S.u k*S.lift k i := by
  cases s
  · simp only [point,basePt,a]; omega
  · rfl

theorem parent_dvd_u (k : ℕ) (s : Side) : S.parent k s ∣ S.u k := by
  cases s
  · exact dvd_mul_left ..
  · exact dvd_mul_right ..

theorem old_safe {k : ℕ} {i : Digit} (h : i ∈ S.retained k) (s : Side) :
    S.Safe (S.history k s) (S.key k (S.child k s)) (S.point k s i) := by
  cases s
  · exact (S.mem_retained.mp h).2.1
  · exact (S.mem_retained.mp h).2.2

theorem history_step {k : ℕ} (hb : S.block (k+1) = S.block k) (s : Side) :
    S.history (k+1) s = S.history k s ∪ (S.retained k).image (S.point k s) := by
  cases s <;> simp [history,old,hb,retained,point]

theorem history_reset {k : ℕ} (hb : S.block (k+1) ≠ S.block k) (s : Side) :
    S.history (k+1) s = ∅ := by cases s <;> simp [history,old,hb]

theorem occupied_iff (k : ℕ) : S.Occupied k ↔
    ∀ s r, occupancy (S.history k s) (S.key k (S.parent k s)) r ≤ S.K₀ := by
  constructor
  · intro h s
    cases s
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h .a,h .b⟩

theorem floorG_add {k m : ℕ} (z : ℕ) (hm : S.G k ∣ m) :
    S.floorG k (z+m) = S.floorG k z + m := by
  obtain ⟨t,rfl⟩ := hm
  simp only [floorG,Nat.add_mul_div_left _ _ (S.G_pos _),Nat.mul_add]

theorem point_res (k : ℕ) (s : Side) (i : Digit) :
    S.point k s i ≡ S.basePt k i.1 s [MOD S.parent k s] := by
  rw [S.point_eq]
  exact (Nat.ModEq.refl _).add ((dvd_mul_of_dvd_left (S.parent_dvd_u _ _) _).modEq_zero_nat)

theorem point_label {k : ℕ} (hk : 1 ≤ k) (s : Side) (i : Digit) :
    (S.label k (S.point k s i) : ZMod (S.M k)) =
      S.floorG k (S.basePt k i.1 s) + (S.u k : ZMod (S.M k))*(i.2.1 + (S.tau k (S.x k i.1) : ℕ)) := by
  rw [label, ZMod.natCast_mod,S.point_eq,S.floorG_add _ (dvd_mul_of_dvd_left (S.G_dvd_u hk) _)]
  simp [lift,Nat.cast_add,Nat.cast_mul]

theorem y_from_res {k : ℕ} (hk : 1 ≤ k) {y y' : ℕ} (hy : y < S.P k) (hy' : y' < S.P k)
    (s : Side) (ht : S.tag k y s = S.tag k y' s)
    (h : S.basePt k y s ≡ S.basePt k y' s [MOD S.parent k s]) : y = y' := by
  cases s with
  | a =>
    change S.slot k y = S.slot k y' at ht
    simp only [basePt,parent,ht] at h
    have h₁ := Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ h)
    have h₂ := Nat.ModEq.cancel_left_of_coprime (S.PQ_cop hk).symm h₁
    have hx := h₂.eq_of_lt_of_lt (S.x_lt hy) (S.x_lt hy')
    have := congrArg (S.firstY k) hx
    have := S.firstY_le k y
    have := S.firstY_le k y'
    unfold slot at ht
    omega
  | b =>
    have h₁ := Nat.ModEq.add_left_cancel' (S.V k) h
    exact (Nat.ModEq.cancel_left_of_coprime (S.PQ_cop hk) h₁).eq_of_lt_of_lt hy hy'

theorem digit_key_inj {k : ℕ} {i j : Digit} (hi : i ∈ S.candidates k) (hj : j ∈ S.candidates k)
    (s : Side) (hkey : S.key k (S.parent k s) (S.point k s i) = S.key k (S.parent k s) (S.point k s j))
    (htag : S.tag k i.1 s = S.tag k j.1 s) (hz : i.2.2 = j.2.2) : i = j := by
  obtain ⟨hk,hyi,hci,_,_⟩ := S.mem_candidates.mp hi
  obtain ⟨_,hyj,hcj,_,_⟩ := S.mem_candidates.mp hj
  have hres : S.point k s i ≡ S.point k s j [MOD S.parent k s] := congrArg Prod.fst hkey
  have hy := S.y_from_res hk hyi hyj s htag
    ((S.point_res k s i).symm.trans (hres.trans (S.point_res k s j)))
  have hl := congrArg (fun r : ℕ × ℕ => (r.2 : ZMod (S.M k))) hkey
  change (S.label k (S.point k s i) : ZMod (S.M k)) = S.label k (S.point k s j) at hl
  rw [S.point_label hk,S.point_label hk,hy] at hl
  have he := ((ZMod.isUnit_iff_coprime _ _).mpr (S.uM_cop hk)).mul_left_cancel (add_left_cancel hl)
  have hc : (i.2.1 : ZMod (S.M k)) = j.2.1 := by
    linear_combination he
  exact Prod.ext hy (Prod.ext (((ZMod.natCast_eq_natCast_iff ..).mp hc).eq_of_lt_of_lt hci hcj) hz)

theorem parent_capacity (k : ℕ) (s : Side) (r : ℕ × ℕ) :
    (fiber (S.candidates k) (fun i => S.key k (S.parent k s) (S.point k s i)) r).card ≤ S.B₀ := by
  classical
  let I := fiber (S.candidates k) (fun i => S.key k (S.parent k s) (S.point k s i)) r
  let f (i : Digit) := (S.tag k i.1 s,i.2.2)
  have hm : Set.MapsTo f (I : Set Digit) (range 2 ×ˢ range (S.L+1) : Finset _) := by
    intro i hi
    have h := S.mem_candidates.mp (mem_fiber.mp hi).1
    apply mem_product.mpr
    refine ⟨mem_range.mpr ?_,mem_range.mpr (by dsimp [f]; omega)⟩
    cases s
    · exact Nat.lt_succ_of_le (S.slot_le h.1 i.1)
    · exact (by decide : 0 < 2)
  have inj : (I : Set Digit).InjOn f := by
    intro i hi j hj hf
    obtain ⟨hi,hir⟩ := mem_fiber.mp hi
    obtain ⟨hj,hjr⟩ := mem_fiber.mp hj
    exact S.digit_key_inj hi hj s (hir.trans hjr.symm) (Prod.mk.inj hf).1 (Prod.mk.inj hf).2
  simpa [I,B₀] using card_le_card_of_injOn f hm inj


theorem parent_dvd_child (k : ℕ) (s : Side) : S.parent k s ∣ S.child k s := by
  cases s with
  | a =>
    by_cases he : S.block (k+1) = S.block k
    · obtain ⟨t,_,ht,_⟩ := S.refineQ k he
      simp [parent,child,childA,he,ht]
    · simp [parent,child,childA,he]
  | b =>
    by_cases he : S.block (k+1) = S.block k
    · obtain ⟨t,_,ht,_⟩ := S.refineP k he
      simp [parent,child,childB,he,ht]
    · simp [parent,child,childB,he]

def coarseKey (m : ℕ) (r : ℕ × ℕ) := (r.1 % m, r.2)

theorem coarseKey_key {m d : ℕ} (hd : m ∣ d) (k z : ℕ) :
    coarseKey m (S.key k d z) = S.key k m z := by
  simp [key,coarseKey,Nat.mod_mod_of_dvd _ hd]

theorem occupancy_le_parent (T : Finset ℕ) {m d : ℕ} (hd : m ∣ d) (k : ℕ) (r : ℕ × ℕ) :
    occupancy T (S.key k d) r ≤ occupancy T (S.key k m) (coarseKey m r) := by
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, (S.coarseKey_key hd k z).symm.trans (congrArg (coarseKey m) he)⟩

theorem image_capacity (k : ℕ) (s : Side) (r : ℕ × ℕ) :
    occupancy ((S.retained k).image (S.point k s)) (S.key k (S.parent k s)) r ≤ S.B₀ := by
  let T := fiber (S.candidates k) (fun i => S.key k (S.parent k s) (S.point k s i)) r
  have hs : (((S.retained k).image (S.point k s)).filter fun z => S.key k (S.parent k s) z = r)
      ⊆ T.image (S.point k s) := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨i,mem_fiber.mpr ⟨(S.mem_retained.mp hi).1,he⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (S.parent_capacity k s r))

private theorem occupancy_union (T U : Finset ℕ) (key : ℕ → ℕ × ℕ) (r : ℕ × ℕ) :
    occupancy (T ∪ U) key r ≤ occupancy T key r + occupancy U key r := by
  unfold occupancy
  rw [filter_union]
  exact card_union_le ..

theorem after_child (k : ℕ) (occ : S.Occupied k) (s : Side) (r : ℕ × ℕ) :
    occupancy (S.history k s ∪ (S.retained k).image (S.point k s)) (S.key k (S.child k s)) r ≤ S.K₀ := by
  let key := S.key k (S.child k s)
  let T := S.history k s
  let U := (S.retained k).image (S.point k s)
  have div := S.parent_dvd_child k s
  have h₁ : occupancy T key r ≤ S.K₀ :=
    (S.occupancy_le_parent T div k r).trans (S.occupied_iff k |>.mp occ s _)
  have h₂ : occupancy U key r ≤ S.B₀ :=
    (S.occupancy_le_parent U div k r).trans (S.image_capacity k s _)
  have hu := occupancy_union T U key r
  change occupancy (T ∪ U) key r ≤ S.K₀
  by_cases hn : ∃ z ∈ U, key z = r
  · obtain ⟨z,hz,hk⟩ := hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hs : occupancy T key (key (S.point k s i)) ≤ S.K₀ - S.B₀ := S.old_safe hi s
    rw [hk] at hs
    have : S.B₀ ≤ S.K₀ := by unfold K₀; omega
    omega
  · have empty : U.filter (fun z => key z = r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hn ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have : occupancy U key r = 0 := by simp [occupancy,empty]
    omega

theorem occupied (k : ℕ) : S.Occupied k := by
  induction k with
  | zero => simp [Occupied,old,occupancy]
  | succ k ih =>
    apply (S.occupied_iff _).mpr
    intro s r
    by_cases hb : S.block (k+1) = S.block k
    · rw [S.history_step hb]
      have e : S.key (k+1) (S.parent (k+1) s) = S.key k (S.child k s) := by
        funext z
        cases s <;> simp [key,label,floorG,G,M,parent,child,childA,childB,hb]
      rw [e]
      exact S.after_child k ih s r
    · simp [S.history_reset hb,occupancy]

theorem final_capacity (k : ℕ) (occ : S.Occupied k) (s : Side) (r : ℕ × ℕ) :
    occupancy (S.history k s ∪ (S.retained k).image (S.point k s)) (S.key k (S.parent k s)) r ≤ S.K₀+S.B₀ :=
  (occupancy_union ..).trans (Nat.add_le_add ((S.occupied_iff k).mp occ s r) (S.image_capacity k s r))

theorem point_mem_history {j k : ℕ} (hj : j < k) (hb : S.block j = S.block k)
    {i : Digit} (hi : i ∈ S.retained j) (s : Side) : S.point j s i ∈ S.history k s := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h₁ : j ≤ k := by omega
    have h₂ := S.block_mono h₁
    have h₃ := S.block_mono (Nat.le_succ k)
    change S.block j = S.block (k+1) at hb
    change S.block k ≤ S.block (k+1) at h₃
    have he : S.block (k+1) = S.block k := by omega
    rw [S.history_step he]
    rcases h₁.eq_or_lt with rfl|hlt
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    · exact mem_union_left _ (ih hlt (by omega))

theorem occupancy_eq_fiber (T : Finset ℕ) (f : ℕ → ℕ × ℕ) (r : ℕ × ℕ) :
    occupancy T f r = (fiber T f r).card := by
  unfold occupancy
  congr 1
  ext i
  simp

/-- At most one child of a parent can exceed the safety threshold. -/
theorem dangerous_unique {k : ℕ} (occ : S.Occupied k) (s : Side) {x y : ℕ}
    (hp : S.key k (S.parent k s) x = S.key k (S.parent k s) y)
    (hx : ¬ S.Safe (S.history k s) (S.key k (S.child k s)) x)
    (hy : ¬ S.Safe (S.history k s) (S.key k (S.child k s)) y) :
    S.key k (S.child k s) x = S.key k (S.child k s) y := by
  let T := S.history k s
  let f := S.key k (S.child k s)
  let p := S.key k (S.parent k s)
  let X := fiber T f (f x)
  let Y := fiber T f (f y)
  by_contra h
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact h ((mem_fiber.mp hz).2.symm.trans (mem_fiber.mp hz').2)
  have tr {i j : ℕ} (hh : f i = f j) : p i = p j := by
    simpa only [f,p,S.coarseKey_key (S.parent_dvd_child k s)] using congrArg (coarseKey (S.parent k s)) hh
  have sub : X ∪ Y ⊆ fiber T p (p x) := by
    intro i hi
    rcases mem_union.mp hi with he|he
    · obtain ⟨hz,hz'⟩ := mem_fiber.mp he
      exact mem_fiber.mpr ⟨hz,tr hz'⟩
    · obtain ⟨hz,hz'⟩ := mem_fiber.mp he
      exact mem_fiber.mpr ⟨hz,(tr hz').trans hp.symm⟩
  have hp' : occupancy T p (p x) ≤ S.K₀ := (S.occupied_iff k).mp occ s (p x)
  rw [occupancy_eq_fiber] at hp'
  have hc := (card_le_card sub).trans hp'
  rw [card_union_of_disjoint dis] at hc
  unfold Safe at hx hy
  rw [occupancy_eq_fiber] at hx hy
  change ¬ X.card ≤ S.K₀-S.B₀ at hx
  change ¬ Y.card ≤ S.K₀-S.B₀ at hy
  unfold K₀ at *
  omega


def stride (k : ℕ) : Side → ℕ
  | .a => S.M k*S.P k
  | .b => S.M k*S.Q k

theorem X_stride (k : ℕ) (s : Side) : S.X k = S.parent k s*S.stride k s := by
  cases s <;> unfold X parent stride u <;> ring

theorem wheel {k : ℕ} (hk : 1 ≤ k) (s : Side) :
    ∃ t ≥ 8, S.child k s = S.parent k s*t ∧ t.Coprime (S.stride k s) := by
  cases s with
  | a =>
    have h₃ := S.three_dvd_Q k
    have hM := Nat.Coprime.of_dvd_left (h₃.trans (show S.Q k ∣ S.u k from dvd_mul_left ..)) (S.uM_cop hk)
    have cop := hM.mul_right (Nat.Coprime.of_dvd_left h₃ (S.PQ_cop hk).symm)
    by_cases he : S.block (k+1) = S.block k
    · simpa [child,childA,he,parent,stride] using S.refineQ k he
    · exact ⟨9,by decide,by simp [child,childA,he,parent,Nat.mul_comm],cop.pow_left 2⟩
  | b =>
    have h₂ : 2 ∣ S.P k := (by decide : 2 ∣ 4).trans (S.four_dvd_P (by omega))
    have hM := Nat.Coprime.of_dvd_left (h₂.trans (show S.P k ∣ S.u k from dvd_mul_right ..)) (S.uM_cop hk)
    have cop := hM.mul_right (Nat.Coprime.of_dvd_left h₂ (S.PQ_cop hk))
    by_cases he : S.block (k+1) = S.block k
    · simpa [child,childB,he,parent,stride] using S.refineP k he
    · exact ⟨8,by decide,by simp [child,childB,he,parent,Nat.mul_comm],cop.pow_left 3⟩

theorem orbit (k y c z : ℕ) (s : Side) :
    S.point k s (y,c,z) = S.point k s (y,c,0) + S.X k * z := by
  simp only [S.point_eq,lift,Nat.mul_zero,Nat.add_zero,X]
  ring

theorem common_parent {k : ℕ} (hk : 1 ≤ k) (s : Side) (y c z z' : ℕ) :
    S.key k (S.parent k s) (S.point k s (y,c,z)) = S.key k (S.parent k s) (S.point k s (y,c,z')) := by
  apply Prod.ext
  · exact (S.point_res k s (y,c,z)).trans (S.point_res k s (y,c,z')).symm
  · change S.label k _ = S.label k _
    have eq := (S.point_label hk s (y,c,z)).trans (S.point_label hk s (y,c,z')).symm
    exact ((ZMod.natCast_eq_natCast_iff ..).mp eq).eq_of_lt_of_lt (Nat.mod_lt _ (S.M_pos _)) (Nat.mod_lt _ (S.M_pos _))

theorem orbit_separates {k : ℕ} (hk : 1 ≤ k) (s : Side) (y c z : ℕ) {i j : ℕ}
    (hi : i < 8) (hj : j < 8)
    (he : S.key k (S.child k s) (S.point k s (y,c,z+i)) = S.key k (S.child k s) (S.point k s (y,c,z+j))) :
    i = j := by
  obtain ⟨t,ht,hm,hcop⟩ := S.wheel hk s
  have hp : 0 < S.parent k s := by cases s; exact S.Q_pos _; exact S.P_pos _
  have h : S.point k s (y,c,z+i) ≡ S.point k s (y,c,z+j) [MOD S.child k s] := congrArg Prod.fst he
  rw [S.orbit k y c (z+i),S.orbit k y c (z+j)] at h
  have hh := Nat.ModEq.add_left_cancel' _ h
  rw [hm,S.X_stride k s,Nat.mul_assoc,Nat.mul_assoc] at hh
  have h₁ := Nat.ModEq.mul_left_cancel' hp.ne' hh
  have h₂ := Nat.ModEq.cancel_left_of_coprime hcop h₁
  exact (Nat.ModEq.add_left_cancel' z h₂).eq_of_lt_of_lt (by omega) (by omega)

noncomputable def badTest (k : ℕ) (s : Side) (f : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (range 8).filter (fun i => ¬ S.Safe (S.history k s) (S.key k (S.child k s)) (f i))

theorem badTest_le {k : ℕ} (hk : 1 ≤ k) (occ : S.Occupied k) (s : Side)
    (y c z : ℕ) (f : ℕ → ℕ) (hf : ∀ i < 8, f i < 8)
    (inj : ∀ i < 8, ∀ j < 8, f i = f j → i = j) :
    (S.badTest k s (fun i => S.point k s (y,c,z+f i))).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  have he := S.dangerous_unique occ s (S.common_parent hk s y c _ _) hi' hj'
  exact inj i hi j hj (S.orbit_separates hk s y c z (hf i hi) (hf j hj) he)

theorem exists_safe_lifts {k : ℕ} (hk : 1 ≤ k) (occ : S.Occupied k)
    (y c y' c' total : ℕ) (h : 7 ≤ total) :
    ∃ z z', z+z'=total ∧
      (∀ s, S.Safe (S.history k s) (S.key k (S.child k s)) (S.point k s (y,c,z))) ∧
      (∀ s, S.Safe (S.history k s) (S.key k (S.child k s)) (S.point k s (y',c',z'))) := by
  classical
  let U (s : Side) := S.badTest k s fun i => S.point k s (y,c,0+i)
  let V (s : Side) := S.badTest k s fun i => S.point k s (y',c',(total-7)+(7-i))
  have hu (s : Side) : (U s).card ≤ 1 := S.badTest_le hk occ s y c 0 id (by simp) (by simp)
  have hv (s : Side) : (V s).card ≤ 1 := S.badTest_le hk occ s y' c' (total-7) (7-·) (by intros; omega) (by intros; omega)
  have card4 (X Y Z W : Finset ℕ) : ((X ∪ Y) ∪ (Z ∪ W)).card ≤ X.card + Y.card + (Z.card+W.card) :=
    (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..))
  have small := card4 (U .a) (U .b) (V .a) (V .b)
  have hn : ¬ range 8 ⊆ (U .a ∪ U .b) ∪ (V .a ∪ V .b) := by
    intro hs
    have hc := card_le_card hs
    rw [card_range] at hc
    have := hu .a; have := hu .b; have := hv .a; have := hv .b
    omega
  obtain ⟨i,hi,hn⟩ := not_subset.mp hn
  have hi' := mem_range.mp hi
  simp only [mem_union,not_or] at hn
  refine ⟨i,total-i,by omega,?_,?_⟩
  · intro s
    have he : i ∉ U s := by cases s; exact hn.1.1; exact hn.1.2
    simpa [U,badTest,hi] using he
  · intro s
    have he : i ∉ V s := by cases s; exact hn.2.1; exact hn.2.2
    have eq : total-7+(7-i)=total-i := by omega
    simpa [V,badTest,hi,eq] using he

end Schedule
end BoundedRank

/-! Coverage of the entire interval from 16 X to S.L X by a single stage. -/

open Finset
namespace BoundedRank
open StageData
namespace Schedule
variable (S : Schedule)

private theorem solve_digit {a m : ℕ} (hm : 0 < m) (cop : a.Coprime m) (w : ℕ) :
    ∃ x < m, a*x ≡ w [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let x : ZMod m := (a:ZMod m)⁻¹*w
  refine ⟨x.val,ZMod.val_lt _,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  dsimp [x]
  rw [← mul_assoc,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr cop),one_mul]

theorem coverage_base {k n : ℕ} (hk : 1 ≤ k) (lo : 16*S.X k ≤ n) (hi : n ≤ S.L*S.X k) :
    ∃ x < S.Q k, ∃ y < S.P k, ∃ R, n = S.U k + S.V k + S.P k*x + S.Q k*y + S.u k*R ∧
      14*S.M k ≤ R+2 ∧ 2*S.M k+R ≤ S.L*S.M k := by
  let w := n - (S.U k + S.V k)
  obtain ⟨x,hx,hxr⟩ := solve_digit (S.Q_pos k) (S.PQ_cop hk) w
  obtain ⟨y,hy,hyr⟩ := solve_digit (S.P_pos k) (S.PQ_cop hk).symm w
  have hmod : S.P k*x + S.Q k*y ≡ w [MOD S.u k] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (S.PQ_cop hk)).mp
    exact ⟨by simpa using hyr,by simpa using hxr⟩
  have bound : S.U k + S.V k + S.P k*x + S.Q k*y ≤ 2*S.X k+2*S.u k := by
    have a := Nat.mul_le_mul_left (S.P k) (show x+1 ≤ S.Q k from hx)
    have b := Nat.mul_le_mul_left (S.Q k) (show y+1 ≤ S.P k from hy)
    rw [Nat.mul_add_one] at a b
    rw [Nat.mul_comm (S.Q k) (S.P k)] at b
    unfold U V u
    omega
  have ux : S.u k ≤ S.X k := Nat.le_mul_of_pos_left _ (S.M_pos k)
  have hle : S.P k*x + S.Q k*y ≤ w := by dsimp [w]; omega
  obtain ⟨R,hR⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
  have eq : n = S.U k + S.V k + S.P k*x + S.Q k*y + S.u k*R := by dsimp [w] at hR; omega
  refine ⟨x,hx,y,hy,R,eq,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := S.u k) _ (S.u_pos k)
    unfold X at lo bound
    nlinarith only [lo,bound,eq]
  · apply Nat.le_of_mul_le_mul_left (c := S.u k) _ (S.u_pos k)
    have b : 2*S.X k ≤ S.U k + S.V k + S.P k*x + S.Q k*y := by unfold U V; omega
    unfold X at b hi
    nlinarith only [hi,eq,b]

theorem covers_stage (k n : ℕ) (hk : 1 ≤ k) (lo : 16*S.X k ≤ n)
    (hi : n ≤ S.L*S.X k) (occ : S.Occupied k) :
    ∃ i ∈ S.retained k, ∃ j ∈ S.retained k, S.a k i + S.b k j = n := by
  obtain ⟨x,hx,y,hy,R,eq,hlo,hhi⟩ := S.coverage_base hk lo hi
  let t := S.tau k x
  let t' := S.tau k (S.x k y)
  let r := R - t - t'
  obtain ⟨c,hc,d,hd,hcC,hdC,hcd⟩ := S.basis_lifts hk r
  have ht : t < S.M k := S.tau_lt ..
  have ht' : t' < S.M k := S.tau_lt ..
  have hle : c+d ≤ r := by dsimp [r]; omega
  obtain ⟨T,hT⟩ := (Nat.modEq_iff_dvd' hle).mp hcd
  have hsum : R = c+d+t+t'+S.M k*T := by dsimp [r] at hT hle; omega
  have hTlo : 7 ≤ T := by
    apply Nat.le_of_mul_le_mul_left (c := S.M k) _ (S.M_pos k)
    omega
  have hThi : T ≤ S.L := by
    apply Nat.le_of_mul_le_mul_left (c := S.M k) _ (S.M_pos k)
    rw [Nat.mul_comm (S.M k) S.L]
    omega
  let y₀ := S.firstY k x
  obtain ⟨z,z',hz,hgood,hgood'⟩ := S.exists_safe_lifts hk occ y₀ c y d T hTlo
  have ha : (y₀,c,z) ∈ S.retained k := S.mem_retained.mpr
    ⟨S.mem_candidates.mpr ⟨hk,S.firstY_lt hk hx,hc,hcC,by dsimp; omega⟩,hgood .a,hgood .b⟩
  have hb : (y,d,z') ∈ S.retained k := S.mem_retained.mpr
    ⟨S.mem_candidates.mpr ⟨hk,hy,hd,hdC,by dsimp; omega⟩,hgood' .a,hgood' .b⟩
  refine ⟨_,ha,_,hb,?_⟩
  simp only [a,b,lift,y₀,S.x_firstY hk,S.slot_firstY hk,zero_mul,Nat.add_zero]
  rw [eq,hsum,←hz]
  dsimp [t,t']
  ring

end Schedule
end BoundedRank

/-! Cofiniteness, infinitude, and transport of the pointwise gap to increasing enumerations. -/

open Filter Finset
namespace BoundedRank
open StageData

open scoped Pointwise
namespace Schedule
variable (S : Schedule)

theorem global_coverage
    (cover : ∀ k n, 1 ≤ k → 16*S.X k ≤ n → n ≤ S.L*S.X k →
      ∃ i ∈ S.retained k, ∃ j ∈ S.retained k, S.a k i + S.b k j = n) :
    S.A.Infinite ∧ S.B.Infinite ∧ 0 ∉ S.A ∧ 0 ∉ S.B ∧
      ∀ᶠ n : ℕ in atTop, n ∈ S.A + S.B := by
  have ma {k : ℕ} {i : Digit} (hi : i ∈ S.retained k) : S.a k i ∈ S.A := ⟨⟨k,i,hi⟩,rfl⟩
  have mb {k : ℕ} {i : Digit} (hi : i ∈ S.retained k) : S.b k i ∈ S.B := ⟨⟨k,i,hi⟩,rfl⟩
  have stage (k : ℕ) (hk : 1 ≤ k) : ∃ i, i ∈ S.retained k := by
    obtain ⟨i,hi,_⟩ := cover k _ hk le_rfl (Nat.mul_le_mul_right _ (by have := S.BX_pos; unfold L; omega : 16 ≤ S.L))
    exact ⟨i,hi⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨k,hn,hk⟩ : ∃ k : ℕ, n < k ∧ 1 ≤ k := ⟨n+1,by omega,by omega⟩
    obtain ⟨i,hi⟩ := stage k hk
    have h : k ≤ S.X k := S.X_strict.id_le _
    exact ⟨S.a k i, ma hi,lt_of_lt_of_le (by omega) (S.point_lo k i).1⟩
  · apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨k,hn,hk⟩ : ∃ k : ℕ, n < k ∧ 1 ≤ k := ⟨n+1,by omega,by omega⟩
    obtain ⟨i,hi⟩ := stage k hk
    have h : k ≤ S.X k := S.X_strict.id_le _
    exact ⟨S.b k i, mb hi,lt_of_lt_of_le (by omega) (S.point_lo k i).2⟩
  · rintro ⟨⟨k,i,hi⟩,h⟩
    exact (lt_of_lt_of_le (S.X_pos k) (S.point_lo k i).1).ne' h
  · rintro ⟨⟨k,i,hi⟩,h⟩
    exact (lt_of_lt_of_le (S.X_pos k) (S.point_lo k i).2).ne' h
  · filter_upwards [eventually_ge_atTop (16*S.X 1)] with n hn
    have exists_k : ∃ k, n < 16*S.X k := ⟨n+1,by have h : n+1 ≤ S.X (n+1) := S.X_strict.id_le _; omega⟩
    let t := Nat.find exists_k
    have ht : n < 16*S.X t := Nat.find_spec exists_k
    have hk : 1 < t := by
      by_contra! h
      have := S.X_strict.monotone h
      omega
    let k := t-1
    have he : k+1=t := by dsimp [k]; omega
    have lo := Nat.find_min exists_k (show k < t by omega)
    have hi := S.X_step k
    rw [he] at hi
    have hhi : n ≤ S.L*S.X k := by unfold L; nlinarith only [ht,hi]
    obtain ⟨i,hi,j,hj,eq⟩ := cover k n (by omega) (by omega) hhi
    exact ⟨_,⟨⟨k,i,hi⟩,rfl⟩,_,⟨⟨k,j,hj⟩,rfl⟩,eq⟩

end Schedule
end BoundedRank
