module

public import FixedPair
public import NearbyEstimates
public import NearbyWidth

@[expose] public section

/-!
# From a nearby-block sum to the width theorem

In the ordinary range K ≤ L and 100C ≤ D, a representation in the
block coordinates yields a candidate of the prefix comparison theorem.
All candidates with the same n, Pⱼ, mⱼ, C, γ and Z have the same
`PrefixData`, even when the smaller block changes.
-/
namespace Erdos1145.Bridge

open NearbyWidth

/-- The least nonnegative residue ρ_Z uses only the larger-block data. -/
def residue (n Pj mj C γ Z : Int) : Int :=
  (Z*(n/Pj-C*mj^2)) % (mj-γ)

def fixedPrefixes (n Pj mj C γ Z : Int) (hPj : 0 < Pj) (hmj : 0 < mj) :
    PrefixData where
  rNum := n%Pj
  rDen := Pj
  tNum := residue n Pj mj C γ Z
  tDen := mj
  rDenPos := hPj
  tDenPos := hmj

/-- The two summands are written in their block coordinates. The parameter
s belongs to the larger block, t to the smaller block, h is the longer
lower tail, and low is the sum of the disjoint bottom digits.
No information about s or the larger tag is needed for this implication. -/
theorem fromBlockSum (side : Side) (K L : Nat) (n Pj mj P m D C γ Z s t h low : Int)
    (hPj : 0 < Pj) (hmj : 0 < mj) (hP : 0 < P)
    (hPscale : Pj = radix L * P) (hmscale : m = radix L * D)
    (hmjscale : mj = Z*m) (hC : 1 ≤ C) (hD : 100*C ≤ D)
    (hZ : Z = 1 ∨ Z = 4) (hγ : γ = 1 ∨ γ = -1)
    (hL : K ≤ L) (ht0 : 0 ≤ t) (ht : t < 2*C*m)
    (hh : Word side L h) (hlow0 : 0 ≤ low) (hlow : low < P)
    (haccept : Admissible K C ((C*m^2+(m+γ)*t)/(m*m)))
    (hsum : n = Pj*(C*mj^2+(mj-γ)*s)+P*(C*m^2+(m+γ)*t+h)+low) :
    Nonempty (Candidate side K C γ Z (fixedPrefixes n Pj mj C γ Z hPj hmj) L) := by
  let Q := radix L
  let τ := t/Q
  let l := t%Q
  let N := n/P
  let ρ := residue n Pj mj C γ Z
  let T := ρ/(Z*D)
  let U := ρ%(Z*D)
  let H := (C*m^2+(m+γ)*t)/(m*m)
  have hQ := radix_pos L
  have hD0 : 0 < D := by omega
  have hZ0 : 0 < Z := by rcases hZ with rfl | rfl <;> decide
  have hZD := Int.mul_pos hZ0 hD0
  have hγ' : γ = -1 ∨ γ = 1 := hγ.symm
  have hτ0 : 0 ≤ τ := Int.ediv_nonneg ht0 (Int.le_of_lt hQ)
  have hτ : τ < 2*C*D := by
    apply (Int.ediv_lt_iff_lt_mul hQ).2
    rw [hmscale] at ht
    grind only
  have htdecomp : t = Q*τ+l := by
    dsimp [τ, l]; rw [Int.mul_comm Q, Int.ediv_mul_add_emod]
  have hl0 : 0 ≤ l := Int.emod_nonneg _ (by dsimp [Q]; omega)
  have hl : l < Q := Int.emod_lt_of_pos _ hQ
  have hN : N = Q*(C*(Z*m)^2+(Z*m-γ)*s)+C*m^2+(m+γ)*t+h := by
    let V := Q*(C*(Z*m)^2+(Z*m-γ)*s)+C*m^2+(m+γ)*t+h
    have hn : n = low+P*V := by
      dsimp [V, Q]
      rw [hsum, hPscale, hmjscale]
      grind only
    change n/P = V
    rw [hn, Int.add_mul_ediv_left _ _ (by omega),
        Int.ediv_eq_zero_of_lt hlow0 hlow, Int.zero_add]
  obtain ⟨ε,k,hε0,hε1,hdig,heq⟩ := Estimates.deriveEquations N Q D m C Z γ s t τ l h
    hQ hmscale htdecomp hl0 hl hh.1 hh.2.1 hγ' hN
  have hNdiv : N/Q = n/Pj := by
    dsimp [N,Q]
    rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt hP), Int.mul_comm P, ← hPscale]
  have hρ : (Z*(N/Q-C*(Z*m)^2))%(Z*m-γ) = ρ := by
    rw [hNdiv, ← hmjscale]
    rfl
  rw [hρ] at heq
  have hM : 0 < mj-γ := by
    have hDm : D ≤ m := by
      have hp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ radix L by omega) (Int.le_of_lt hD0)
      simpa [hmscale] using hp
    rw [hmjscale]
    rcases hZ with rfl | rfl <;> rcases hγ with rfl | rfl <;> omega
  let x : FixedPair.Candidate C Z γ m D Q ρ (N%Q) :=
    ⟨k,l,ε,τ,h,hl0,hl,hτ0,hτ,hε0,hε1,hdig,heq⟩
  have hCm : 2*C ≤ m := by
    have hp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ radix L by omega) (Int.le_of_lt hD0)
    have : D ≤ m := by simpa [hmscale] using hp
    omega
  have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ (by omega : mj-γ ≠ 0)
  have hρM : ρ < Z*m-γ := hmjscale ▸ Int.emod_lt_of_pos _ hM
  have hk := FixedPair.quotient_bound x hC (by omega) hD0 hQ
    (by rw [hmscale]; exact Int.mul_comm _ _) hZ hγ hρ0 hρM
  let B := -γ*(l-T-k*Q)
  have hdecomp : ρ = Z*D*T+U := by
    dsimp [T,U]
    rw [Int.mul_comm (Z*D), Int.ediv_mul_add_emod]
  have hdisp := Estimates.displacementIdentity C Z γ m D Q τ l ε ρ k T U B
    hγ' hmscale heq hdecomp rfl
  have herror := Estimates.displacementError C Z γ D τ ε k U B hC hD hZ hγ'
    hε0 hε1 (by have hkl : -50*C ≤ k := hk.1; omega) hk.2 (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hZD) hdisp
  have htag := Estimates.tagEstimate C m D Q γ t τ l H hQ hD0 hmscale hCm
    ht0 ht htdecomp hl0 hl hγ' rfl
  have hboth := Estimates.nearbyEstimates C Z D τ H B hC hD0 hZ hτ0 hτ
    htag.1 htag.2 herror.1 herror.2
  let data := fixedPrefixes n Pj mj C γ Z hPj hmj
  have hrprefix : N%Q = prefixAt data.rNum data.rDen L := by
    change (n/P)%Q = Q*(n%Pj)/Pj
    rw [hPscale]
    exact Estimates.residuePrefix _ _ _ hP hQ
  have htprefix : T = prefixAt data.tNum data.tDen L := by
    change ρ/(Z*D) = Q*ρ/mj
    rw [hmjscale, hmscale]
    exact Estimates.quotientPrefix _ _ _ _ hQ
  have hcon := Estimates.digitCongruence γ l h (N%Q) ε Q T k B hdig rfl
  rw [Int.emod_eq_of_lt hh.1 hh.2.1, hrprefix, htprefix] at hcon
  have hdigits : Word side L ((signedPrefix data γ L+B)%radix L) := hcon ▸ hh
  exact ⟨⟨H, B, hL, haccept, hdigits, hboth.2.1, hboth.2.2, hboth.1.1, hboth.1.2⟩⟩

/-- The other summand occupies the other bit in each base-four digit. -/
def opposite : Side → Side | .a => .b | .b => .a

private theorem smallDigit {side k x} (hx : Word side (k+1) x) :
    x%4 = 0 ∨ x%4 = nonzeroDigit side := by
  simpa [radix] using hx.2.2 0 (by omega)

private theorem digitSum {side : Side} {x y : Int}
    (hx : x = 0 ∨ x = nonzeroDigit side)
    (hy : y = 0 ∨ y = nonzeroDigit (opposite side)) :
    0 ≤ x+y ∧ x+y < 4 := by
  cases side <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Opposite lower words have no carry out of their joint digit range. -/
theorem oppositeLowRange {side k x y}
    (hx : Word side k x) (hy : Word (opposite side) k y) : x+y < radix k := by
  induction k generalizing x y with
  | zero =>
    have hx0 := hx.1; have hy0 := hy.1
    have hx1 := hx.2.1; have hy1 := hy.2.1
    simp [radix] at hx1 hy1 ⊢
    omega
  | succ k ih =>
    have htop := ih (wordUpper (L := k) (s := 1) hx) (wordUpper (L := k) (s := 1) hy)
    have hd := digitSum (smallDigit hx) (smallDigit hy)
    have hx4 := Int.ediv_mul_add_emod x 4
    have hy4 := Int.ediv_mul_add_emod y 4
    rw [radix_add]
    change x+y < radix k * 4
    change x/4+y/4 < radix k at htop
    omega

/-- A sum of two opposite words uniquely identifies both words. -/
theorem oppositeLowUnique {side k x y x' y'}
    (hx : Word side k x) (hy : Word (opposite side) k y)
    (hx' : Word side k x') (hy' : Word (opposite side) k y')
    (heq : x+y=x'+y') : x=x' ∧ y=y' := by
  induction k generalizing x y x' y' with
  | zero =>
    have bound {s v} (h : Word s 0 v) : v = 0 := by
      have lo := h.1; have hi := h.2.1
      simp [radix] at hi
      omega
    exact ⟨(bound hx).trans (bound hx').symm, (bound hy).trans (bound hy').symm⟩
  | succ k ih =>
    have hxd := smallDigit hx; have hyd := smallDigit hy
    have hxd' := smallDigit hx'; have hyd' := smallDigit hy'
    have hd := digitSum hxd hyd; have hd' := digitSum hxd' hyd'
    have hx4 := Int.ediv_mul_add_emod x 4
    have hy4 := Int.ediv_mul_add_emod y 4
    have hx4' := Int.ediv_mul_add_emod x' 4
    have hy4' := Int.ediv_mul_add_emod y' 4
    have hquot : x/4+y/4 = x'/4+y'/4 := by omega
    have hlo : x%4+y%4 = x'%4+y'%4 := by omega
    have hhi := ih (wordUpper (L := k) (s := 1) hx) (wordUpper (L := k) (s := 1) hy)
      (wordUpper (L := k) (s := 1) hx') (wordUpper (L := k) (s := 1) hy') hquot
    change x/4=x'/4 ∧ y/4=y'/4 at hhi
    cases side <;> simp [nonzeroDigit, opposite] at hxd hyd hxd' hyd' <;> omega

/-- The same implication as fromBlockSum starting directly from the two
digit expansions. In particular, no assumption about a carry out of their
common bottom digits is needed. -/
theorem fromDigitBlocks (side : Side) (K e L : Nat) (n Pj mj m D C γ Z s t x y : Int)
    (hPj : 0 < Pj) (hmj : 0 < mj) (hPscale : Pj = radix (e+L))
    (hmscale : m = radix L * D) (hmjscale : mj = Z*m) (hC : 1 ≤ C)
    (hD : 100*C ≤ D) (hZ : Z = 1 ∨ Z = 4) (hγ : γ = 1 ∨ γ = -1)
    (hL : K ≤ L) (ht0 : 0 ≤ t) (ht : t < 2*C*m)
    (hx : Word side (e+L) x) (hy : Word (opposite side) e y)
    (haccept : Admissible K C ((C*m^2+(m+γ)*t)/(m*m)))
    (hsum : n = Pj*(C*mj^2+(mj-γ)*s)+x+radix e*(C*m^2+(m+γ)*t)+y) :
    Nonempty (Candidate side K C γ Z (fixedPrefixes n Pj mj C γ Z hPj hmj) L) := by
  let P := radix e
  have hx' : Word side (L+e) x := by rwa [Nat.add_comm]
  have hupper := wordUpper hx'
  have hbottom := wordLow hx (show e ≤ e+L by omega)
  have hlow := oppositeLowRange hbottom hy
  have hsplit := Int.emod_add_mul_ediv x P
  have hPscale' : Pj = radix L * P := by rw [hPscale, Nat.add_comm, radix_add]
  exact fromBlockSum side K L n Pj mj P m D C γ Z s t (x/P) (x%P+y)
    hPj hmj (radix_pos e) hPscale' hmscale hmjscale hC hD hZ hγ hL ht0 ht hupper
    (Int.add_nonneg hbottom.1 hy.1) hlow haccept (by dsimp [P] at *; grind only)

/-- A target n admits a block sum with length difference L, for fixed
larger-block data and orientation. Only the smaller tag must be accepted.
The concrete construction also restricts s and tests the larger tag, so it
gives a subset of this class. -/
def OccursAtLength (side : Side) (n Pj mj m γ : Int) (L : Nat) : Prop :=
  ∃ (e : Nat) (D s t x y : Int),
    Pj = radix (e+L) ∧ m = radix L * D ∧ 1 ≤ D ∧
    0 ≤ t ∧ t < 2*paperC*m ∧ Word side (e+L) x ∧ Word (opposite side) e y ∧
    Admissible 48 paperC ((paperC*m^2+(m+γ)*t)/(m*m)) ∧
    n = Pj*(paperC*mj^2+(mj-γ)*s)+x+radix e*(paperC*m^2+(m+γ)*t)+y

/-- Short lengths, small D, and the remaining regular range exhaust the
actual digit-block sums. -/
theorem occurringEligible {side n Pj mj m γ Z L} (hPj : 0 < Pj) (hmj : 0 < mj)
    (hmjscale : mj = Z*m) (hZ : Z = 1 ∨ Z = 4) (hγ : γ = 1 ∨ γ = -1)
    (ho : OccursAtLength side n Pj mj m γ L) :
    EligibleLength side γ Z m (fixedPrefixes n Pj mj paperC γ Z hPj hmj) L := by
  obtain ⟨e,D,s,t,x,y,hPscale,hmScale,hD,ht0,ht,hx,hy,ha,hsum⟩ := ho
  by_cases hshort : L < 48
  · exact Or.inl hshort
  by_cases hsmall : D < 100*paperC
  · exact Or.inr (Or.inl ⟨D, hmScale, hD, hsmall⟩)
  exact Or.inr (Or.inr (fromDigitBlocks side 48 e L n Pj mj m D paperC γ Z s t x y
    hPj hmj hPscale hmScale hmjscale (by decide) (by omega) hZ hγ (by omega)
    ht0 ht hx hy ha hsum))

/-- Every duplicate-free family of lengths supporting actual digit-block sums
for fixed n,j,γ,Z has at most 168 elements, including the exceptional lengths. -/
theorem occurringLengthCount {side n Pj mj m γ Z} (hPj : 0 < Pj) (hmj : 0 < mj)
    (hmjscale : mj = Z*m) (hZ : Z = 1 ∨ Z = 4) (hγ : γ = 1 ∨ γ = -1)
    (lengths : List Nat) (hn : lengths.Nodup)
    (ho : ∀ L ∈ lengths, OccursAtLength side n Pj mj m γ L) : lengths.length ≤ 168 :=
  eligibleLengthCount hγ hZ lengths hn (fun L hL =>
    occurringEligible hPj hmj hmjscale hZ hγ (ho L hL))

end Erdos1145.Bridge
