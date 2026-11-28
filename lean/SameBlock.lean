module

public import Mathlib.Data.Nat.Prime.Basic
public import DigitSplit
public import CoverageInterval

@[expose] public section

namespace Erdos1145.Construction

open NearbyWidth

set_option exponentiation.threshold 1100
set_option maxRecDepth 4096

private def T : ℕ := 80*4^48

private def testRow (v : ℕ) (hv : 2^1001 ≤ v) (s b dir x : ℤ)
    (hs : s=1 ∨ s= -1) (hb : b=1 ∨ b= -1) (hd : dir=1 ∨ dir= -1) :
    TagDensity.TrialRow :=
  ⟨.same,v,s,b,dir,(C:ℤ)*v*v+((v:ℤ)+s)*x,by exact_mod_cast hv,hs,hb,hd⟩

private theorem raw_eq (v : ℕ) (hv : 2^1001 ≤ v) (up : Bool) (b dir x : ℤ)
    (hb : b=1 ∨ b= -1) (hd : dir=1 ∨ dir= -1) (k y : ℕ)
    (hy : (y:ℤ)=x+dir*((v:ℤ)+b)*k) :
    TagDensity.rawTag
      (testRow v hv (if up then 1 else -1) b dir x (by cases up <;> decide) hb hd) k =
      tag v y up := by
  have hv1 : 1 ≤ v := le_trans (by decide : 1 ≤ 2^1001) hv
  cases up <;> simp [testRow,TagDensity.rawTag,CoverageSlopes.coefficients,tag,coeff,
    Nat.cast_sub hv1,hy] <;> congr 1 <;> ring

theorem coprime_steps {i : ℕ} (hi : first ≤ i) : (m i-1).gcd (m i+1) = 1 := by
  let g := (m i-1).gcd (m i+1)
  have ha : g ∣ m i-1 := Nat.gcd_dvd_left .. 
  have hb : g ∣ m i+1 := Nat.gcd_dvd_right ..
  have hv := m_four hi
  have h2 : g ∣ 2 := by
    have h := Nat.dvd_sub hb ha
    rwa [show m i+1-(m i-1)=2 by omega] at h
  rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h|h
  · exact h
  · have hw := (width_spec hi).1
    have even : 2 ∣ m i := by
      unfold m
      exact dvd_pow_self 2 (by omega)
    rw [h] at hb
    omega

/-- Every coefficient in the central equal-block interval can be obtained
with both indices passing both retention tests. -/
theorem same_high {i H : ℕ} (hi : first ≤ i)
    (lo : 5*(C:ℤ)*m i*m i-2 ≤ 2*(H:ℤ)) (up : 2*(H:ℤ) ≤ 11*(C:ℤ)*m i*m i) :
    ∃ a b, Retained (m i) a ∧ Retained (m i) b ∧
      coeff (m i) a false + coeff (m i) b true = H := by
  let v := m i
  have hv := m_min hi
  have v4 : (4:ℤ) ≤ v := by exact_mod_cast m_four hi
  have hv1 : 1 ≤ v := by omega
  let p := v-1
  let q := v+1
  have ep : (p:ℤ) = (v:ℤ)-1 := Nat.cast_sub hv1
  have eq : (q:ℤ) = (v:ℤ)+1 := by simp [q]
  let U := 2*(C:ℤ)*v-1
  let x := (H:ℤ)-2*C*v*v
  change _ ≤ 2*(H:ℤ) at lo
  change 2*(H:ℤ) ≤ 11*(C:ℤ)*v*v at up
  change 5*(C:ℤ)*v*v-2 ≤ _ at lo
  have hsq := sq_nonneg ((v:ℤ)-2)
  obtain ⟨a,b,run⟩ := CoverageInterval.consecutive_solutions p q T U U x
    (by dsimp [p]; omega) (by dsimp [q]; omega) (coprime_steps hi) (by positivity)
    (by rw [eq]; dsimp [U,C,T]; nlinarith only [v4])
    (by rw [ep]; dsimp [U,C,T]; nlinarith only [v4])
    (by rw [ep,eq]; dsimp [x,C,T]; unfold C at lo; push_cast at *; nlinarith only [lo,v4,hsq])
    (by rw [ep,eq]; dsimp [U,x,C,T]; unfold C at up; push_cast at *; nlinarith only [up,v4,hsq])
  let a₀ := testRow v hv (-1) 1 1 a (by decide) (by decide) (by decide)
  let a₁ := testRow v hv 1 1 1 a (by decide) (by decide) (by decide)
  let b₀ := testRow v hv (-1) (-1) (-1) b (by decide) (by decide) (by decide)
  let b₁ := testRow v hv 1 (-1) (-1) b (by decide) (by decide) (by decide)
  obtain ⟨k,hk,good⟩ := TagDensity.retainedTrial a₀ a₁ b₀ b₁
  obtain ⟨ha0,ha1,hb0,hb1,he⟩ := run k (by positivity)
    (by exact_mod_cast (show k ≤ T from hk.le.trans (by decide)))
  let u := (a+q*k).toNat
  let w := (b-p*k).toNat
  have eu : (u:ℤ)=a+(q:ℤ)*k := Int.toNat_of_nonneg ha0
  have ew : (w:ℤ)=b-(p:ℤ)*k := Int.toNat_of_nonneg hb0
  have ua : (u:ℤ)=a+1*((v:ℤ)+1)*k := by rw [eu,eq]; ring
  have wb : (w:ℤ)=b+(-1)*((v:ℤ)+(-1))*k := by rw [ew,ep]; ring
  have ru (s : Bool) : Admissible 48 paperC (tag v u s) := by
    rw [←raw_eq v hv s 1 1 a (by decide) (by decide) k u ua]
    cases s
    · exact good a₀ (by simp)
    · exact good a₁ (by simp)
  have rw' (s : Bool) : Admissible 48 paperC (tag v w s) := by
    rw [←raw_eq v hv s (-1) (-1) b (by decide) (by decide) k w wb]
    cases s
    · exact good b₀ (by simp)
    · exact good b₁ (by simp)
  refine ⟨u,w,⟨?_,ru false,ru true⟩,⟨?_,rw' false,rw' true⟩,?_⟩
  · change u < 2*C*v
    exact_mod_cast (show (u:ℤ) < 2*(C:ℤ)*v by rw [eu]; dsimp [U] at ha1; omega)
  · change w < 2*C*v
    exact_mod_cast (show (w:ℤ) < 2*(C:ℤ)*v by rw [ew]; dsimp [U] at hb1; omega)
  · change C*v*v+p*u+(C*v*v+q*w)=H
    have hh : (C:ℤ)*v*v+p*u+((C:ℤ)*v*v+q*w)=H := by
      rw [eu,ew]; dsimp [x] at he; linarith only [he]
    exact_mod_cast hh

/-- Every integer between 5/2 and 11/2 times the start of an active
block belongs to A+B, with both summands from that block. -/
theorem same_block_coverage {i n : ℕ} (hi : first ≤ i)
    (lo : 5*start i ≤ 2*n) (up : 2*n ≤ 11*start i) :
    ∃ a ∈ A, ∃ b ∈ B, a+b=n := by
  let H := n/P i
  let r := n%P i
  have hp : 0 < P i := pow_pos (by decide : 0 < (4:ℕ)) _
  have hr : r < P i := Nat.mod_lt _ hp
  have hsum : r+P i*H=n := Nat.mod_add_div .. 
  have st : start i=P i*(C*m i*m i) := by unfold start; rw [←scale hi]; ring
  rw [st] at lo up
  have hlo : 5*(C*m i*m i) ≤ 2*(H+1) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [lo,hsum,hr]
  have hup : 2*H ≤ 11*(C*m i*m i) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [up,hsum,Nat.zero_le r]
  obtain ⟨a,b,ha,hb,h⟩ := same_high hi (H:=H)
    (by have h' : (5:ℤ)*(C*m i*m i:ℕ) ≤ 2*((H:ℤ)+1) := by exact_mod_cast hlo
        push_cast at h'; linarith)
    (by have h' : 2*(H:ℤ) ≤ 11*(C*m i*m i:ℕ) := by exact_mod_cast hup
        push_cast at h'; linarith)
  obtain ⟨d,f,hd,hf,hef⟩ := digit_split (e i) r hr
  let ca : Code := ⟨i,a,d,hi,ha,hd⟩
  let cb : Code := ⟨i,b,f,hi,hb,hf⟩
  refine ⟨val false ca,⟨ca,rfl⟩,val true cb,⟨cb,rfl⟩,?_⟩
  change P i*coeff (m i) a false+1*d+(P i*coeff (m i) b true+2*f)=n
  rw [←h,←hef] at hsum
  linarith only [hsum]

end Erdos1145.Construction
