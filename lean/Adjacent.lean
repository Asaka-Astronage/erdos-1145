module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Positivity
public import SameBlock

@[expose] public section

namespace Erdos1145.Construction.Adjacent

open NearbyWidth

set_option exponentiation.threshold 1100
set_option maxRecDepth 4096

/-- Multipliers of the common low-word unit for the smaller and larger blocks. -/
def S (jump : Bool) : ℕ := if jump then 4 else 1
def L (jump : Bool) : ℕ := if jump then 1 else 4
def p (j : Bool) (v : ℕ) := S j * (v-1)
def q (j : Bool) (v : ℕ) := L j * (S j*v+1)

theorem odd_pow_five (k : ℕ) : 2^(2*k+1)%5=2 ∨ 2^(2*k+1)%5=3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem coprime {i : ℕ} (hi : first ≤ i) (j : Bool) : (p j (m i)).Coprime (q j (m i)) := by
  let v := m i
  have hv : 4 ≤ v := m_four hi
  cases j with
  | false =>
    change (1*(v-1)).Coprime (4*(1*v+1))
    simp only [one_mul]
    have he : 2 ∣ v := dvd_pow_self 2 (by have := (width_spec hi).1; omega)
    have ho : Odd (v-1) := ⟨(v-2)/2,by omega⟩
    have h4 : (v-1).Coprime (2^2) := ho.coprime_two_right.pow_right 2
    exact h4.mul_right (coprime_steps hi)
  | true =>
    change (4*(v-1)).gcd (1*(4*v+1))=1
    rw [one_mul]
    let g := (4*(v-1)).gcd (4*v+1)
    have ha : g ∣ 4*(v-1) := Nat.gcd_dvd_left .. 
    have hb : g ∣ 4*v+1 := Nat.gcd_dvd_right ..
    have h5 : g ∣ 5 := by
      have h := Nat.dvd_sub hb ha
      rwa [show 4*v+1-4*(v-1)=5 by omega] at h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 h5 with h|h
    · exact h
    · rw [h] at hb
      have hh : v%5=2 ∨ v%5=3 := odd_pow_five _
      omega

private def row (j big : Bool) : CoverageSlopes.Row :=
  match j,big with
  | false,false => .adjacentSmall
  | false,true => .same
  | true,false => .jumpSmall
  | true,true => .jumpLarge

private def sideWidth (j big : Bool) (v : ℕ) := if big then S j*v else v
private def step (j big : Bool) (v : ℕ) : ℤ := if big then -(p j v : ℤ) else q j v
private def direction (big : Bool) : ℤ := if big then -1 else 1
private def sign (up : Bool) : ℤ := if up then 1 else -1

private def trial (j big up : Bool) (v : ℕ) (hv : 2^1001 ≤ v) (x : ℤ) : TagDensity.TrialRow :=
  let w : ℤ := sideWidth j big v
  ⟨row j big,v,sign up,direction big,direction big,(C:ℤ)*w*w+(w+sign up)*x,
    by exact_mod_cast hv,by cases up <;> decide,by cases big <;> decide,by cases big <;> decide⟩

private theorem tag_eq (j big up : Bool) (v : ℕ) (hv : 2^1001 ≤ v) (x : ℤ) (k t : ℕ)
    (ht : (t:ℤ) = x + step j big v*k) :
    TagDensity.rawTag (trial j big up v hv x) k = tag (sideWidth j big v) t up := by
  have h1 : 1 ≤ v := (by decide : 1 ≤ 2^1001).trans hv
  have h4 : 1 ≤ 4*v := by omega
  cases j <;> cases big <;> cases up <;>
    simp [trial,TagDensity.rawTag,row,sideWidth,sign,direction,CoverageSlopes.coefficients,
      tag,coeff,S,L,p,q,step,Nat.cast_sub h1,Nat.cast_sub h4,ht] <;> congr 1 <;> ring

private def T : ℕ := 80*4^48

/-- The adjacent-block interval, expressed in the common unit and rounded down. -/
theorem high {i H : ℕ} (hi : first ≤ i) (j : Bool)
    (lo : 21*(C:ℤ)*S j*m i*m i-4 ≤ 4*(H:ℤ))
    (up : 2*(H:ℤ) ≤ 21*(C:ℤ)*S j*m i*m i) :
    ∃ a b, Retained (m i) a ∧ Retained (S j*m i) b ∧
      S j*coeff (m i) a false + L j*coeff (S j*m i) b true = H := by
  let v := m i
  have hv := m_min hi
  have vpos : 16 ≤ v := (by decide : 16 ≤ 2^1001).trans hv
  have vi : (16:ℤ) ≤ v := by exact_mod_cast vpos
  have h1 : 1 ≤ v := by omega
  let U := 2*(C:ℤ)*v-1
  let V := 2*(C:ℤ)*(S j)*v-1
  let x := (H:ℤ)-5*C*(S j)*v*v
  have hsq := sq_nonneg ((v:ℤ)-8)
  have ep : (p j v:ℤ)=S j*((v:ℤ)-1) := by simp [p,Nat.cast_sub h1]
  have eq : (q j v:ℤ)=L j*((S j:ℤ)*v+1) := by simp [q]
  change 21*(C:ℤ)*S j*v*v-4 ≤ _ at lo
  change _ ≤ 21*(C:ℤ)*S j*v*v at up
  obtain ⟨a,b,run⟩ := CoverageInterval.consecutive_solutions (p j v) (q j v) T U V x
    (by cases j <;> simp [p,S] <;> omega)
    (by cases j <;> simp [q,S,L])
    (coprime hi j) (by positivity)
    (by rw [eq]; cases j <;> norm_num [L,S,U,C,T] <;> nlinarith only [vi])
    (by rw [ep]; cases j <;> norm_num [V,S,C,T] <;> nlinarith only [vi])
    (by rw [ep,eq]; cases j <;> norm_num [S,L,x,C,T] at lo ⊢ <;> nlinarith only [lo,vi,hsq])
    (by rw [ep,eq]; cases j <;> norm_num [S,L,U,V,x,C,T] at up ⊢ <;> nlinarith only [up,vi,hsq])
  obtain ⟨k,hk,good⟩ := TagDensity.retainedTrial (trial j false false v hv a)
    (trial j false true v hv a) (trial j true false v hv b) (trial j true true v hv b)
  obtain ⟨ha0,ha1,hb0,hb1,he⟩ := run k (by positivity)
    (by exact_mod_cast (show k ≤ T from hk.le.trans (by decide)))
  let u := (a+q j v*k).toNat
  let w := (b-p j v*k).toNat
  have eu : (u:ℤ)=a+(q j v:ℤ)*k := Int.toNat_of_nonneg ha0
  have ew : (w:ℤ)=b-(p j v:ℤ)*k := Int.toNat_of_nonneg hb0
  have ru (s : Bool) : Admissible 48 paperC (tag v u s) := by
    change Admissible 48 paperC (tag (sideWidth j false v) u s)
    rw [←tag_eq j false s v hv a k u eu]
    cases s <;> apply good <;> simp
  have rb (s : Bool) : Admissible 48 paperC (tag (S j*v) w s) := by
    have h : (w:ℤ) = b+step j true v*k := by rw [ew]; simp [step,sub_eq_add_neg]
    change Admissible 48 paperC (tag (sideWidth j true v) w s)
    rw [←tag_eq j true s v hv b k w h]
    cases s <;> apply good <;> simp
  refine ⟨u,w,⟨?_,ru false,ru true⟩,⟨?_,rb false,rb true⟩,?_⟩
  · exact_mod_cast (show (u:ℤ)<2*(C:ℤ)*v by rw [eu]; dsimp [U] at ha1; omega)
  · exact_mod_cast (show (w:ℤ)<2*(C:ℤ)*(S j*v) by rw [ew]; dsimp [V] at hb1; linarith)
  · change S j*(C*v*v+(v-1)*u)+L j*(C*(S j*v)*(S j*v)+(S j*v+1)*w)=H
    zify [h1]
    rw [eu,ew]
    unfold x at he
    rw [ep,eq] at *
    cases j <;> norm_num [S,L] at he ⊢ <;> linarith only [he]

end Erdos1145.Construction.Adjacent
