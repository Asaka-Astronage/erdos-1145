module

public import FarGeometry
public import FarFold

@[expose] public section

namespace Erdos1145.Construction.Far

open NearbyWidth

def W {n j s} (a : Pair n j s) := val s a.sm + low (!s) a.lg
def head {n j s} (a : Pair n j s) := low (!s) a.lg / P a.sm.i
def tailWord {n j s} (a : Pair n j s) := low (!s) a.lg % P a.sm.i
def band {n j s} (a : Pair n j s) := head a / (m a.sm.i*m a.sm.i)
def flag {n j s} (a : Pair n j s) : Bool :=
  decide (FarFold.lo (width a.sm.i) (head a)+FarFold.hi (width a.sm.i) (head a)=m a.sm.i-1)

private theorem prefixes {n j s} (a : Pair n j s) :
    Word (kind (!s)) (e a.sm.i) (tailWord a:ℤ) ∧
    Word (kind (!s)) (max (e a.sm.i) (e a.lg.i)-e a.sm.i) (head a:ℤ) := by
  let k := e a.sm.i
  let z := max k (e a.lg.i)-k
  have hz : z+k=max k (e a.lg.i) := Nat.sub_add_cancel (le_max_left ..)
  have hw : Word (kind (!s)) (z+k) (low (!s) a.lg:ℤ) :=
    word_pad (low_word _ _) (by rw [hz]; exact le_max_right ..)
  constructor
  · have h := wordLow hw (show k ≤ z+k by omega)
    simpa [tailWord,k,radix,P] using h
  · have h := wordUpper (L:=z) (s:=k) hw
    simpa [head,k,radix,P] using h

private theorem complementary (s : Bool) : Bridge.opposite (kind s)=kind (!s) := by cases s <;> rfl

theorem decomposed {n j s} (a : Pair n j s) :
    W a/P a.sm.i=coeff (m a.sm.i) a.sm.t s+head a ∧
    W a%P a.sm.i=low s a.sm+tailWord a := by
  have h := (prefixes a).1
  rw [←complementary s] at h
  have hlo := Bridge.oppositeLowRange (low_word s a.sm) h
  have lt : low s a.sm+tailWord a < P a.sm.i := by
    rw [radix_eq] at hlo
    exact_mod_cast hlo
  have form' : W a=(low s a.sm+tailWord a)+P a.sm.i*(coeff (m a.sm.i) a.sm.t s+head a) := by
    have hsplit := Nat.mod_add_div (low (!s) a.lg) (P a.sm.i)
    change tailWord a+P a.sm.i*head a=low (!s) a.lg at hsplit
    change P a.sm.i*coeff (m a.sm.i) a.sm.t s+low s a.sm+low (!s) a.lg=_
    linarith only [hsplit]
  rw [form',Nat.add_mul_div_left _ _ (posP _),Nat.div_eq_of_lt lt,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  simp

private theorem residual_eq {n j s} (a b : Pair n j s) (ht : a.lg.t=b.lg.t) : W a=W b := by
  have ha := form a; have hb := form b; rw [ht] at ha; dsimp [W]; omega

private theorem high_eq {n j s} (a b : Pair n j s) (ht : a.lg.t=b.lg.t) (hi : a.sm.i=b.sm.i) :
    step s (m b.sm.i)*a.sm.t+head a=step s (m b.sm.i)*b.sm.t+head b := by
  have ha := (decomposed a).1
  rw [residual_eq a b ht,hi,(decomposed b).1] at ha
  dsimp [step,coeff] at *; omega

theorem band_spread {n j s} (a b : Pair n j s) (ht : a.lg.t=b.lg.t) (hi : a.sm.i=b.sm.i) :
    band a < band b+foldK := by
  let v := m b.sm.i
  have hv : 4 ≤ v := m_four b.sm.active
  have hstride : step s v ≤ v+1 := by cases s <;> simp [step]; omega
  have hb := b.sm.retained.1
  change b.sm.t < 2*C*v at hb
  have he := high_eq a b ht hi
  change step s v*a.sm.t+head a=step s v*b.sm.t+head b at he
  have h₁ := Nat.mul_le_mul_right b.sm.t hstride
  have h₂ := Nat.mul_le_mul_left (v+1) hb.le
  have hv' := Nat.mul_le_mul_left (2*C*v) (show 1 ≤ v by omega)
  have hh : head a ≤ head b+(4*C)*(v*v) := by nlinarith only [he,h₁,h₂,hv',Nat.zero_le (step s v*a.sm.t)]
  have pos := Nat.mul_pos (show 0<v by omega) (show 0<v by omega)
  have hdiv := Nat.div_le_div_right (c:=v*v) hh
  rw [Nat.add_mul_div_right _ _ pos] at hdiv
  unfold band foldK
  rw [hi]
  change head a/(v*v)<head b/(v*v)+(4*C+2)
  omega

theorem recover_small {n j s} (a b : Pair n j s) (ht : a.lg.t=b.lg.t) (hi : a.sm.i=b.sm.i)
    (hb : band a=band b) (hf : flag a=flag b) : val s a.sm=val s b.sm := by
  let w := width b.sm.i
  let v := m b.sm.i
  have odd : w%2=1 := by dsimp [w,width]; omega
  have hv : 4 ≤ v := m_four b.sm.active
  let bit := match kind (!s) with | .a => 0 | .b => 1
  have spec (r : Pair n j s) : FarFold.ParityWord bit (head r) := by
    have hw := FarFold.parity_of_word (prefixes r).2
    cases s <;> exact hw
  have he := high_eq a b ht hi
  have hr : head a % step s v = head b % step s v := by
    simpa [v] using congrArg (· % step s (m b.sm.i)) he
  have hband : head a/(2^w*2^w)=head b/(2^w*2^w) := by
    unfold band at hb; rwa [hi] at hb
  have hflag : (FarFold.lo w (head a)+FarFold.hi w (head a)=2^w-1) ↔
      (FarFold.lo w (head b)+FarFold.hi w (head b)=2^w-1) := by
    unfold flag at hf; rw [hi] at hf; exact decide_eq_decide.mp hf
  have headEq : head a=head b := by
    by_cases h : s=true
    · have plus : head a%(v+1)=head b%(v+1) := by simpa [step,h] using hr
      exact FarFold.plus_stride_unique odd (spec a) (spec b) hband (by exact_mod_cast plus)
    · have minus : head a%(v-1)=head b%(v-1) := by simpa [step,h] using hr
      apply FarFold.minus_stride_unique_with_flag odd (spec a) (spec b) hband _ hflag
      change (head a:ℤ)%((v:ℤ)-1)=(head b:ℤ)%((v:ℤ)-1)
      have eq : (v:ℤ)-1=((v-1:ℕ):ℤ) := by omega
      rw [eq]
      exact_mod_cast minus
  rw [headEq] at he
  have st : 0<step s v := by cases s <;> dsimp [step] <;> omega
  have hparam := Nat.eq_of_mul_eq_mul_left st (Nat.add_right_cancel he)
  have lo := (decomposed a).2
  rw [residual_eq a b ht,hi,(decomposed b).2] at lo
  have ha := low_word s a.sm
  have atail := (prefixes a).1
  rw [hi] at ha atail
  have btail := (prefixes b).1
  rw [←complementary s] at atail btail
  have hwords := Bridge.oppositeLowUnique ha atail (low_word s b.sm) btail (by exact_mod_cast lo.symm)
  have hl : low s a.sm=low s b.sm := by exact_mod_cast hwords.1
  change P a.sm.i*coeff (m a.sm.i) a.sm.t s+low s a.sm=P b.sm.i*coeff (m b.sm.i) b.sm.t s+low s b.sm
  rw [hi,hparam,hl]

end Erdos1145.Construction.Far
