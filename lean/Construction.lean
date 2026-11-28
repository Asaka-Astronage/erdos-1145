module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TagDensity

@[expose] public section

/-! The actual sets of §1 and the simultaneous parametrization of their
increasing enumerations. A code uses the low word d of A; the matching
low word of B is 2d, as in the definition D_B(e) = 2 D_A(e). -/
namespace Erdos1145.Construction

open NearbyWidth

set_option exponentiation.threshold 1100
set_option maxRecDepth 4096

def C : ℕ := 80000 * 4^48
def first : ℕ := 1001^2
def width (i : ℕ) := 2*((i.sqrt-1)/2)+1
def m (i : ℕ) := 2^(width i)
def e (i : ℕ) := i-width i
def P (i : ℕ) := 4^(e i)
def start (i : ℕ) := C*4^i

def coeff (v t : ℕ) (up : Bool) := C*v*v + (if up then v+1 else v-1)*t

def tag (v t : ℕ) (up : Bool) : ℤ := (coeff v t up : ℤ)/((v:ℤ)*v)

def Retained (v t : ℕ) : Prop :=
  t < 2*C*v ∧ Admissible 48 paperC (tag v t false) ∧ Admissible 48 paperC (tag v t true)

structure Code where
  i : ℕ
  t : ℕ
  d : ℕ
  active : first ≤ i
  retained : Retained (m i) t
  word : Word .a (e i) d

def val (s : Bool) (c : Code) :=
  P c.i * coeff (m c.i) c.t s + (if s then 2 else 1)*c.d

def A := Set.range (val false)
def B := Set.range (val true)

theorem width_spec {i : ℕ} (hi : first ≤ i) :
    1001 ≤ width i ∧ width i ≤ i.sqrt ∧ i.sqrt ≤ width i+1 := by
  have hs : 1001 ≤ i.sqrt := Nat.le_sqrt'.2 hi
  unfold width
  omega

theorem scale {i : ℕ} (hi : first ≤ i) : P i*m i*m i = 4^i := by
  have hw := (width_spec hi).2.1.trans (Nat.sqrt_le_self _)
  have h4 : 2^(width i)*2^(width i) = (4:ℕ)^(width i) := by
    rw [← Nat.mul_pow]
  unfold P m
  rw [Nat.mul_assoc,h4,← pow_add,show e i+width i=i by unfold e; omega]

theorem m_min {i : ℕ} (hi : first ≤ i) : 2^1001 ≤ m i :=
  Nat.pow_le_pow_right (by decide) (width_spec hi).1

theorem m_four {i : ℕ} (hi : first ≤ i) : 4 ≤ m i :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2 ≤ 1001)).trans (m_min hi)

theorem word_bound {k : ℕ} {x : ℤ} (h : Word .a k x) : 3*x < radix k := by
  induction k generalizing x with
  | zero => have := h.1; have := h.2.1; simp [radix] at *; omega
  | succ k ih =>
    have hu := ih (wordUpper (s:=1) h)
    change 3*(x/4) < radix k at hu
    have hlow := h.2.2 0 (by omega)
    simp only [radix, pow_zero, Int.ediv_one, nonzeroDigit] at hlow
    rw [radix_add]
    change 3*x < radix k*4
    omega

theorem low_lt (s : Bool) (c : Code) : (if s then 2 else 1)*c.d < P c.i := by
  have hh := word_bound c.word
  unfold radix at hh
  have hh' : 3*c.d < 4^(e c.i) := by exact_mod_cast hh
  cases s <;> change _ < 4^(e c.i) <;> simp <;> omega

theorem block_bounds (s : Bool) (c : Code) : start c.i ≤ val s c ∧ val s c < start (c.i+1) := by
  let v := m c.i
  let unit := P c.i
  let step := if s then v+1 else v-1
  have hsc : unit*v*v = 4^c.i := scale c.active
  have hv : 4 ≤ v := m_four c.active
  have hc : 1 ≤ C := by decide
  have ht := c.retained.1
  change c.t < 2*C*v at ht
  have hstep : step ≤ v+1 := by cases s <;> simp [step]; omega
  have half : 2 ≤ v := by omega
  have h2 := Nat.mul_le_mul_left (C*v) half
  have hmax : C*v*v+step*c.t < 4*(C*v*v) := by
    have hp := Nat.mul_lt_mul_of_pos_left ht (show 0 < v+1 by omega)
    have hle := Nat.mul_le_mul_right c.t hstep
    nlinarith only [hp,hle,h2]
  have unitPos : 0 < unit := pow_pos (by decide : 0 < (4:ℕ)) _
  have less := Nat.mul_le_mul_left unit (show C*v*v+step*c.t+1 ≤ 4*(C*v*v) by omega)
  have larger := Nat.mul_le_mul_left unit (show C*v*v ≤ C*v*v+step*c.t by omega)
  have hl := low_lt s c
  change _ < unit at hl
  have st : start c.i = unit*(C*v*v) := by unfold start; rw [←hsc]; ring
  have en : start (c.i+1) = 4*(unit*(C*v*v)) := by
    unfold start; rw [pow_succ,←hsc]; ring
  rw [st,en]
  change _ ≤ unit*(C*v*v+step*c.t)+_ ∧ unit*(C*v*v+step*c.t)+_ < _
  constructor <;> nlinarith only [less,larger,hl,Nat.zero_le ((if s then 2 else 1)*c.d)]

private def trial (v : ℕ) (hv : 2^1001 ≤ v) (sign : ℤ) (hs : sign=1 ∨ sign= -1) :
    TagDensity.TrialRow :=
  ⟨.same,v,sign,1,1,paperC*(v:ℤ)*v,by exact_mod_cast hv,hs,Or.inl rfl,Or.inl rfl⟩

/-- Every block already contains a retained parameter, independently of the
coverage proof. Use the progression t=(m+1)k and test both tags. -/
theorem exists_retained (v : ℕ) (hv : 2^1001 ≤ v) : ∃ t, Retained v t := by
  let a := trial v hv (-1) (Or.inr rfl)
  let b := trial v hv 1 (Or.inl rfl)
  obtain ⟨k,hk,h⟩ := TagDensity.retainedTrial a b a b
  have ha := h a (by simp)
  have hb := h b (by simp)
  have hv1 : 1 ≤ v := le_trans (Nat.one_le_pow _ _ (by decide)) hv
  have hkm : k < C := lt_trans hk (by decide : 40*4^48 < C)
  have bounds : (v+1)*k < 2*C*v := by
    have hs : v+1 ≤ 2*v := by omega
    have h1 := Nat.mul_lt_mul_of_pos_left hkm (show 0<v+1 by omega)
    have h2 := Nat.mul_le_mul_right C hs
    nlinarith only [h1,h2]
  refine ⟨(v+1)*k,bounds,?_,?_⟩
  · convert! ha using 2
    simp [a,trial,TagDensity.rawTag,CoverageSlopes.coefficients,tag,coeff,
      Nat.cast_sub hv1,C,paperC,radix]
    ring_nf
  · convert! hb using 2
    simp [b,trial,TagDensity.rawTag,CoverageSlopes.coefficients,tag,coeff,C,paperC,radix]
    ring_nf

end Erdos1145.Construction
