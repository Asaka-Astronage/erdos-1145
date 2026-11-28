module

public import NearbyTotal
public import FarTag

@[expose] public section

namespace Erdos1145.Construction.Far

open NearbyWidth

def low (s : Bool) (c : Code) := (if s then 2 else 1)*c.d
def step (s : Bool) (v : ℕ) := if s then v+1 else v-1

theorem low_word (s : Bool) (c : Code) : Word (kind s) (e c.i) (low s c:ℤ) := by
  convert! valid_word s c using 1; cases s <;> simp [low,wordValue]

structure Pair (n j : ℕ) (s : Bool) where
  sm : Code
  lg : Code
  top : lg.i=j
  ordered : sm.i ≤ j
  far : width j < 2*(j-sm.i)
  sum : val s sm + val (!s) lg=n

def upperK := 8*C+2
def foldK := 4*C+2

theorem radix_eq (k : ℕ) : radix k=((4^k:ℕ):ℤ) := by simp [radix]

theorem posP (j : ℕ) : 0 < P j := pow_pos (by decide) _

theorem small_scale {n j s} (a : Pair n j s) : 4^a.sm.i < P j*m j := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) a.far
  rw [pow_mul] at h
  have same : (2^2:ℕ)=4 := rfl
  rw [same] at h
  have hmul := Nat.mul_lt_mul_of_pos_left h (pow_pos (by decide : 0 < (4:ℕ)) a.sm.i)
  rw [←pow_add,Nat.add_sub_of_le a.ordered,←scale (i:=j) (a.top ▸ a.lg.active)] at hmul
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem residual_bound {n j s} (a : Pair n j s) :
    val s a.sm+low (!s) a.lg < P j*(4*C*m j+1) := by
  have hb := (block_bounds s a.sm).2
  unfold start at hb
  rw [pow_succ] at hb
  have hlow := low_lt (!s) a.lg
  rw [a.top] at hlow
  have h := Nat.mul_le_mul_left (4*C) (small_scale a).le
  dsimp [low]; nlinarith only [hb,hlow,h]

theorem form {n j s} (a : Pair n j s) :
    P j*(C*m j*m j+step (!s) (m j)*a.lg.t) + (val s a.sm+low (!s) a.lg)=n := by
  have h := a.sum
  unfold val at h
  rw [a.top] at h
  dsimp [val,coeff,step,low] at *
  omega

theorem param_spread {n j s} (a b : Pair n j s) : a.lg.t < b.lg.t+upperK := by
  let v := m j
  let t := step (!s) v
  have hv : 4 ≤ v := m_four (a.top ▸ a.lg.active)
  have ht : v ≤ 2*t := by dsimp [t,step]; split <;> omega
  have htp : 1 ≤ t := by omega
  have hs : 4*C*v+1 ≤ t*upperK := by
    have h := Nat.mul_le_mul_left (4*C) ht
    unfold upperK
    nlinarith only [h,htp]
  by_contra! hn
  have hmul := Nat.mul_le_mul_left (P j*t) hn
  have hrec := Nat.mul_le_mul_left (P j) hs
  have ha := form a; have hb := form b; have hbb := residual_bound b
  change P j*(C*v*v+t*a.lg.t)+_=n at ha
  change P j*(C*v*v+t*b.lg.t)+_=n at hb
  change _ < P j*(4*C*v+1) at hbb
  nlinarith only [hmul,hrec,ha,hb,hbb,Nat.zero_le (val s a.sm+low (!s) a.lg)]

def region (i j : ℕ) : ℕ := if P j ≤ start i then 0 else if e j ≤ i+60 then 1 else 2

private theorem tag_from_val (s : Bool) (c : Code) :
    Admissible 48 paperC ((val s c:ℤ)/radix c.i) := by
  have hsc : radix c.i = (P c.i:ℤ)*((m c.i:ℤ)*m c.i) := by
    rw [radix_eq,←scale c.active]; push_cast; ring
  have lowcast : (val s c:ℤ)=(P c.i:ℤ)*(coeff (m c.i) c.t s:ℤ)+(low s c:ℤ) := by
    cases s <;> simp [val,low]
  rw [lowcast,hsc,FarTag.tagFromBlock (by exact_mod_cast posP c.i)
    ⟨by positivity,by exact_mod_cast low_lt s c⟩]
  cases s
  · exact c.retained.2.1
  · exact c.retained.2.2

private theorem marker {n j s} (a : Pair n j s) (hdeep : a.sm.i+60 < e j) :
    (∃ t, FarTag.HighestBelow (kind (!s)) (n:ℤ) (e j) t) ∧
    ∀ t, FarTag.HighestBelow (kind (!s)) (n:ℤ) (e j) t → a.sm.i ≤ t ∧ t ≤ a.sm.i+60 := by
  have rest (b : Bool) (c : Code) : Word (kind b) (e c.i) ((val b c:ℤ)%radix (e c.i)) := by
    have h : val b c % P c.i = low b c := by
      unfold val
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (low_lt ..)]; rfl
    rw [radix_eq]
    change Word _ _ ((val b c:ℤ)%(P c.i:ℤ))
    rw [←Int.natCast_mod,h]
    exact low_word _ _
  have hw : Word (kind (!s)) (e j) ((val (!s) a.lg:ℤ)%radix (e j)) := by
    simpa only [a.top] using rest (!s) a.lg
  have hbound : val s a.sm < 4^(a.sm.i+60) := by
    have h := (block_bounds s a.sm).2
    unfold start at h
    rw [pow_succ] at h
    have hs := Nat.mul_le_mul_left (4^a.sm.i) (show 4*C ≤ 4^60 by decide)
    rw [pow_add]; nlinarith only [h,hs]
  have h := FarTag.highestMarkerLocatesIndex rfl (tag_from_val s a.sm) hw
    (by omega : a.sm.i+48 ≤ e j) hdeep
    ⟨by positivity,by rw [radix_eq]; exact_mod_cast hbound⟩
  have eq : (val s a.sm:ℤ)+(val (!s) a.lg:ℤ)=n := by exact_mod_cast a.sum
  rwa [eq] at h

theorem index_spread {n j s} (a b : Pair n j s) (hp : a.lg.t=b.lg.t)
    (reg : region a.sm.i j=region b.sm.i j) : a.sm.i < b.sm.i+64 := by
  have same : val s a.sm+low (!s) a.lg=val s b.sm+low (!s) b.lg := by
    have ha := form a; have hb := form b; rw [hp] at ha; omega
  unfold region at reg
  split at reg <;> rename_i ha
  · split at reg <;> rename_i hb
    · have hlow := low_lt (!s) b.lg
      rw [b.top] at hlow
      change low (!s) b.lg < P j at hlow
      have h₁ := (block_bounds s a.sm).1
      have h₂ := (block_bounds s b.sm).2
      by_contra! hn
      have mono : start (b.sm.i+2) ≤ start a.sm.i :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) (by omega))
      have st : start (b.sm.i+2)=4*start (b.sm.i+1) := by unfold start; rw [pow_succ (n:=b.sm.i+1)]; ring
      have sb : start b.sm.i ≤ start (b.sm.i+1) :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · split at reg <;> contradiction
  · by_cases hb : P j ≤ start b.sm.i
    · simp [hb] at reg; split at reg <;> contradiction
    · simp only [hb,ite_false] at reg
      split at reg <;> rename_i ba
      · split at reg <;> rename_i bb
        · have he : a.sm.i < e j := by
            by_contra! h
            have hp := Nat.pow_le_pow_right (by decide : 0<4) h
            have hc := Nat.mul_le_mul_right (4^a.sm.i) (by decide : 1≤C)
            unfold P start at ha; omega
          omega
        · contradiction
      · split at reg <;> rename_i bb
        · contradiction
        · obtain ⟨⟨t,ht⟩,h₁⟩ := marker a (by omega)
          have h₂ := (marker b (by omega)).2 t ht
          have h₃ := h₁ t ht
          omega

end Erdos1145.Construction.Far
