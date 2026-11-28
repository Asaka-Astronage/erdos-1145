module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.SetTheory.Cardinal.Finite
public import Representations

@[expose] public section

namespace Erdos1145.Construction

open NearbyWidth

private theorem low_unique {k : ℕ} {a b c d : ℤ} (ha : Word .a k a) (hb : Word .a k b)
    (hc : Word .a k c) (hd : Word .a k d) (h : a+2*b=c+2*d) : a=c ∧ b=d := by
  induction k generalizing a b c d with
  | zero =>
    have z {x : ℤ} (hx : Word .a 0 x) : x=0 := by
      have := hx.1; have := hx.2.1; simp [radix] at *; omega
    exact ⟨(z ha).trans (z hc).symm,(z hb).trans (z hd).symm⟩
  | succ k ih =>
    have digit {x : ℤ} (hx : Word .a (k+1) x) : x%4=0 ∨ x%4=1 := by
      simpa [radix,nonzeroDigit] using hx.2.2 0 (by omega)
    have da := digit ha; have db := digit hb; have dc := digit hc; have dd := digit hd
    have upper : a/4+2*(b/4)=c/4+2*(d/4) := by omega
    have hh := ih (wordUpper (s:=1) ha) (wordUpper (s:=1) hb)
      (wordUpper (s:=1) hc) (wordUpper (s:=1) hd) upper
    change a/4=c/4 ∧ b/4=d/4 at hh
    omega

private def digit (s : Bool) (c : Code) := (if s then 2 else 1)*c.d
private def stride (s : Bool) (v : ℕ) := if s then v+1 else v-1

private theorem jump_coprime (s : Bool) {i : ℕ} (hi : first ≤ i) :
    (4*stride s (m i)).Coprime (stride (!s) (4*m i)) := by
  cases s with
  | false => simpa [Adjacent.p,Adjacent.q,Adjacent.S,Adjacent.L,stride] using Adjacent.coprime hi true
  | true =>
    let v := m i
    change (4*(v+1)).gcd (4*v-1)=1
    let g := (4*(v+1)).gcd (4*v-1)
    have ha : g ∣ 4*(v+1) := Nat.gcd_dvd_left ..
    have hb : g ∣ 4*v-1 := Nat.gcd_dvd_right ..
    have hv : 4 ≤ v := m_four hi
    have h5 : g ∣ 5 := by
      have h := Nat.dvd_sub ha hb
      rwa [show 4*(v+1)-(4*v-1)=5 by omega] at h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 h5 with h|h
    · exact h
    · rw [h] at ha
      have hh : v%5=2 ∨ v%5=3 := Adjacent.odd_pow_five _
      omega

/-- A representation with the first code in the smaller-index block. The
orientation s records whether this code belongs to B. -/
structure AdjacentPair (i n : ℕ) (s : Bool) where
  small : Code
  large : Code
  smallIndex : small.i=i
  largeIndex : large.i=i+1
  sum : val s small + val (!s) large = n

private theorem code_ext {c d : Code} (hi : c.i=d.i) (ht : c.t=d.t) (hd : c.d=d.d) : c=d := by
  cases c; cases d; congr

/-- The exceptional adjacent jump of §4.2, for each fixed orientation and
index. The bound includes both large and small indices of representation
parameters, and is uniform in the represented number and block index. -/
theorem jump_pair_count {i n : ℕ} (hi : first ≤ i) (hj : width (i+1)=width i+2) (s : Bool) :
    Finite (AdjacentPair i n s) ∧ Nat.card (AdjacentPair i n s) ≤ 10*C := by
  let v := m i
  let unit := P (i+1)
  let p := 4*stride s v
  let q := stride (!s) (4*v)
  let base := 4*(C*v*v)+C*(4*v)*(4*v)
  have hv : 4 ≤ v := m_four hi
  have hq : v ≤ q := by cases s <;> dsimp [q,stride] <;> omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < unit := pow_pos (by decide : 0 < (4:ℕ)) _
  have hm : m (i+1)=4*v := by simp [m,hj,v,pow_add,Nat.mul_comm]
  have hwi := (width_spec (i:=i+1) (by omega : first ≤ i+1)).2.1.trans (Nat.sqrt_le_self _)
  have e0 : e i=e (i+1)+1 := by unfold e; omega
  have hp : P i=4*unit := by simp [P,unit,e0,pow_succ,Nat.mul_comm]
  let low (r : AdjacentPair i n s) := digit s r.small+digit (!s) r.large
  let high (r : AdjacentPair i n s) := base+p*r.small.t+q*r.large.t
  have form (r : AdjacentPair i n s) : unit*high r+low r=n := by
    have he := r.sum
    unfold val coeff at he
    rw [r.smallIndex,r.largeIndex,hp,hm] at he
    change _ + (unit*(C*(4*v)*(4*v)+_)+_)=n at he
    dsimp [high,base,p,q,low,digit,stride,v] at *
    linarith only [he]
  have lowBound (r : AdjacentPair i n s) : low r < 5*unit := by
    have h₁ := low_lt s r.small
    have h₂ := low_lt (!s) r.large
    rw [r.smallIndex,hp] at h₁
    rw [r.largeIndex] at h₂
    change _ < unit at h₂
    dsimp [low,digit]; omega
  let label (r : AdjacentPair i n s) : Fin 5 × Fin (2*C) :=
    (⟨low r/unit,(Nat.div_lt_iff_lt_mul hpos).2 (lowBound r)⟩,
     ⟨r.small.t/q,(Nat.div_lt_iff_lt_mul hqpos).2 (by
       have ht := r.small.retained.1
       change r.small.t < 2*C*m r.small.i at ht
       rw [r.smallIndex] at ht
       exact ht.trans_le (Nat.mul_le_mul_left (2*C) hq))⟩)
  have inj : Function.Injective label := by
    intro r t heq
    have h₁ : low r/unit=low t/unit := congrArg (fun z => z.1.val) heq
    have h₂ : r.small.t/q=t.small.t/q := congrArg (fun z => z.2.val) heq
    have fr := form r
    have ft := form t
    have modLow (x : AdjacentPair i n s) : low x%unit=n%unit := by
      rw [←form x]; simp
    have digits : low r=low t := by
      have h := (modLow r).trans (modLow t).symm
      have a := Nat.mod_add_div (low r) unit
      have b := Nat.mod_add_div (low t) unit
      rw [h,h₁] at a; omega
    have eqHigh : high r=high t := Nat.eq_of_mul_eq_mul_left hpos (by omega)
    have eqSteps : p*r.small.t+q*r.large.t=p*t.small.t+q*t.large.t := by
      dsimp [high] at eqHigh; omega
    have hmod : (p*r.small.t) % q=(p*t.small.t) % q := by
      simpa using congrArg (· % q) eqSteps
    have cop : q.Coprime p := (jump_coprime s hi).symm
    have hsmall := Nat.ModEq.cancel_left_of_coprime cop hmod
    change r.small.t%q=t.small.t%q at hsmall
    have st : r.small.t=t.small.t := by
      have a := Nat.mod_add_div r.small.t q; have b := Nat.mod_add_div t.small.t q
      rw [hsmall,h₂] at a; omega
    rw [st] at eqSteps
    have lt' : r.large.t=t.large.t := Nat.eq_of_mul_eq_mul_left hqpos (by omega)
    have words (x : AdjacentPair i n s) : Word .a (e i) (x.small.d:ℤ) ∧ Word .a (e i) (x.large.d:ℤ) := by
      constructor
      · simpa [x.smallIndex] using x.small.word
      · apply word_pad (k:=e (i+1)) _ (by omega)
        simpa [x.largeIndex] using x.large.word
    obtain ⟨rs,rl⟩ := words r
    obtain ⟨ts,tl⟩ := words t
    have ds : r.small.d=t.small.d ∧ r.large.d=t.large.d := by
      cases s with
      | false =>
        simp [low,digit] at digits
        exact_mod_cast low_unique rs rl ts tl (by exact_mod_cast digits)
      | true =>
        simp [low,digit] at digits
        have hd : r.large.d+2*r.small.d=t.large.d+2*t.small.d := by omega
        exact_mod_cast (low_unique rl rs tl ts (by exact_mod_cast hd)).symm
    have se := code_ext (r.smallIndex.trans t.smallIndex.symm) st ds.1
    have le := code_ext (r.largeIndex.trans t.largeIndex.symm) lt' ds.2
    cases r; cases t; congr
  have bound := Nat.card_le_card_of_injective label inj
  refine ⟨Finite.of_injective label inj,?_⟩
  calc
    Nat.card (AdjacentPair i n s) ≤ 5*(2*C) := by simpa using bound
    _ = 10*C := by ring

def AdjacentPair.ordered {i n s} (r : AdjacentPair i n s) : ℕ × ℕ :=
  if s then (val (!s) r.large,val s r.small) else (val s r.small,val (!s) r.large)

private theorem in_pairs {i n s} (r : AdjacentPair i n s) : r.ordered ∈ pairs A B n := by
  have hr := r.sum
  cases s with
  | false => exact mem_pairs.mpr ⟨⟨r.small,rfl⟩,⟨r.large,rfl⟩,hr⟩
  | true =>
    apply mem_pairs.mpr
    exact ⟨⟨r.large,rfl⟩,⟨r.small,rfl⟩,by simpa [Nat.add_comm] using hr⟩

noncomputable def adjacentPairs (i n : ℕ) (s : Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (pairs A B n).filter (fun ab => ∃ r : AdjacentPair i n s, r.ordered=ab)

/-- The same bound for the subset of the actual two-set representation
function, counted as distinct ordered pairs of natural numbers. -/
theorem jump_count {i n : ℕ} (hi : first ≤ i) (hj : width (i+1)=width i+2) (s : Bool) :
    (adjacentPairs i n s).card ≤ 10*C := by
  classical
  obtain ⟨fin,hbound⟩ := jump_pair_count (n:=n) hi hj s
  let _ := fin
  let f (r : AdjacentPair i n s) : ↥(adjacentPairs i n s) :=
    ⟨r.ordered,Finset.mem_filter.mpr ⟨in_pairs r,⟨r,rfl⟩⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨ab,hab⟩
    obtain ⟨r,hr⟩ := (Finset.mem_filter.mp hab).2
    exact ⟨r,Subtype.ext hr⟩
  have h := (Nat.card_le_card_of_surjective f surj).trans hbound
  simpa using h

end Erdos1145.Construction
