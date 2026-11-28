module

public import NearbyBridge

@[expose] public section

/-! # Counting the actual digit-block representations in §6

The larger block and the ratio Z are fixed. The small block length L, both
parameters, and both full lower digit words may vary. The predicates below
relax the constraints on the larger parameter; thus all allowed larger
parameters in the manuscript are included.
-/
namespace Erdos1145.NearbyCount

open NearbyWidth

structure Context where
  n : Int
  top : Nat
  side : Side
  mj : Int
  m : Int
  γ : Int
  Z : Int
  mLower : 2 ≤ m
  scale : mj = Z*m
  sign : γ = 1 ∨ γ = -1
  ratio : Z = 1 ∨ Z = 4

namespace Context

def P (d : Context) (L : Nat) := radix (d.top-L)
def D (d : Context) (L : Nat) := d.m / radix L
def rho (d : Context) := Bridge.residue d.n (radix d.top) d.mj paperC d.γ d.Z
def R (d : Context) (L : Nat) := (d.n/d.P L) % radix L

theorem mjLower (d : Context) : 2 ≤ d.mj := by
  rw [d.scale]; have := d.mLower
  rcases d.ratio with h|h <;> rw [h] <;> omega

theorem modulusPos (d : Context) : 0 < d.mj-d.γ := by
  have h := d.mjLower
  rcases d.sign with hg|hg <;> omega

end Context

/-- The physical data for a representation. x is the entire lower word of
the larger term and y is the entire lower word of the smaller term. -/
structure Rep (d : Context) (L : Nat) where
  s : Int
  t : Int
  x : Int
  y : Int
  fit : L ≤ d.top
  mScale : d.m = radix L * d.D L
  dPos : 0 < d.D L
  tLower : 0 ≤ t
  tUpper : t < 2*paperC*d.m
  largeWord : Word d.side d.top x
  smallWord : Word (Bridge.opposite d.side) (d.top-L) y
  accepted : Admissible 48 paperC ((paperC*d.m^2+(d.m+d.γ)*t)/(d.m*d.m))
  sumEq : d.n = radix d.top*(paperC*d.mj^2+(d.mj-d.γ)*s)+x+
    d.P L*(paperC*d.m^2+(d.m+d.γ)*t)+y

abbrev Arithmetic (d : Context) (L : Nat) :=
  FixedPair.Candidate paperC d.Z d.γ d.m (d.D L) (radix L) d.rho (d.R L)

private theorem lowRange {d L} (a : Rep d L) :
    0 ≤ a.x % d.P L + a.y ∧ a.x % d.P L + a.y < d.P L := by
  have hbottom := wordLow a.largeWord (show d.top-L ≤ d.top by omega)
  exact ⟨Int.add_nonneg hbottom.1 a.smallWord.1, Bridge.oppositeLowRange hbottom a.smallWord⟩

private theorem bigScale {d L} (a : Rep d L) : radix d.top = radix L * d.P L := by
  have h := a.fit
  change radix d.top = radix L * radix (d.top-L)
  rw [← radix_add]; congr 1; omega

private theorem normalized {d L} (a : Rep d L) :
    d.n = a.x % d.P L + a.y + d.P L *
      (radix L*(paperC*d.mj^2+(d.mj-d.γ)*a.s)+paperC*d.m^2+(d.m+d.γ)*a.t+a.x/d.P L) := by
  have hx := Int.emod_add_mul_ediv a.x (d.P L)
  rw [a.sumEq, bigScale a]
  grind only

private theorem lowSum {d L} (a : Rep d L) : a.x % d.P L + a.y = d.n % d.P L := by
  rw [normalized a, Int.add_mul_emod_self_left]
  exact (Int.emod_eq_of_lt (lowRange a).1 (lowRange a).2).symm

private theorem arithmeticWitness {d L} (a : Rep d L) :
    ∃ c : Arithmetic d L, c.l = a.t % radix L ∧ c.tau = a.t / radix L ∧ c.h = a.x / d.P L := by
  let Q := radix L
  let P := d.P L
  let τ := a.t / Q
  let l := a.t % Q
  let N := d.n / P
  let h := a.x / P
  have hp : 0 < P := radix_pos _
  have hq : 0 < Q := radix_pos _
  have hscale : radix d.top = Q*P := bigScale a
  have hsum : N = Q*(paperC*(d.Z*d.m)^2+(d.Z*d.m-d.γ)*a.s) +
      paperC*d.m^2+(d.m+d.γ)*a.t+h := by
    change d.n / d.P L = _
    rw [normalized a, Int.add_mul_ediv_left _ _ (by omega : d.P L ≠ 0),
      Int.ediv_eq_zero_of_lt (lowRange a).1 (lowRange a).2, Int.zero_add, ← d.scale]
  have htop : Word d.side (L+(d.top-L)) a.x := by
    have hf := a.fit; simpa only [show L+(d.top-L) = d.top by omega] using a.largeWord
  have hh := wordUpper htop
  have ht : a.t = Q*τ+l := by dsimp [τ,l]; rw [Int.mul_comm Q, Int.ediv_mul_add_emod]
  have hl0 : 0 ≤ l := Int.emod_nonneg _ (Int.ne_of_gt hq)
  have hlQ : l < Q := Int.emod_lt_of_pos _ hq
  have ht0 : 0 ≤ τ := Int.ediv_nonneg a.tLower (Int.le_of_lt hq)
  have htMax : τ < 2*paperC*d.D L := by
    apply (Int.ediv_lt_iff_lt_mul hq).2
    have he := a.tUpper
    rw [a.mScale] at he
    dsimp [Q]; grind only
  obtain ⟨c,k,hc0,hc1,hdig,heq⟩ := Estimates.deriveEquations N Q (d.D L) d.m paperC
    d.Z d.γ a.s a.t τ l h hq a.mScale ht hl0 hlQ hh.1 hh.2.1 d.sign.symm hsum
  have hNdiv : N/Q = d.n / radix d.top := by
    dsimp [N]
    rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt hp), Int.mul_comm P, ← hscale]
  rw [hNdiv, ← d.scale] at heq
  have heq' : paperC*d.γ*(d.D L)+(d.Z+1)*d.γ*τ+d.Z*(d.D L)*l+d.Z*c =
       d.rho+k*(d.Z*d.m-d.γ) := by
    change _ = (d.Z*(d.n/radix d.top-paperC*d.mj^2))%(d.mj-d.γ)+k*(d.Z*d.m-d.γ)
    simpa only [← d.scale] using heq
  exact ⟨⟨k,l,c,τ,h,hl0,hlQ,ht0,htMax,hc0,hc1,hdig,heq'⟩, rfl,rfl,rfl⟩

private noncomputable def arithmetic {d L} (a : Rep d L) := Classical.choose (arithmeticWitness a)

private theorem recover {d L} {a b : Rep d L} (eq : arithmetic a = arithmetic b) : a=b := by
  have ha := Classical.choose_spec (arithmeticWitness a)
  have hb := Classical.choose_spec (arithmeticWitness b)
  change (arithmetic a).l = _ ∧ (arithmetic a).tau = _ ∧ (arithmetic a).h = _ at ha
  change (arithmetic b).l = _ ∧ (arithmetic b).tau = _ ∧ (arithmetic b).h = _ at hb
  rw [eq] at ha
  have ht := Int.ext_ediv_emod (n := radix L) (ha.2.1.symm.trans hb.2.1) (ha.1.symm.trans hb.1)
  have hLo := Bridge.oppositeLowUnique
    (wordLow a.largeWord (show d.top-L ≤ d.top by omega)) a.smallWord
    (wordLow b.largeWord (show d.top-L ≤ d.top by omega)) b.smallWord
    ((lowSum a).trans (lowSum b).symm)
  have hx := Int.ext_ediv_emod (n := d.P L) (ha.2.2.symm.trans hb.2.2) hLo.1
  have hy := hLo.2
  have eqSum := a.sumEq.symm.trans b.sumEq
  rw [ht,hx,hy] at eqSum
  have hP : 0 < radix d.top := radix_pos _
  have hm := d.modulusPos
  have coarse : paperC*d.mj^2+(d.mj-d.γ)*a.s = paperC*d.mj^2+(d.mj-d.γ)*b.s :=
    Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hP) (by omega)
  have hs : a.s=b.s := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hm) (by omega)
  cases a; cases b; congr

private theorem residueBounds (d : Context) : 0 ≤ d.rho ∧ d.rho < d.Z*d.m-d.γ := by
  rw [← d.scale]
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt d.modulusPos), Int.emod_lt_of_pos _ d.modulusPos⟩

/-- The explicit bound for one length counts full, distinct physical
representations: both parameters and both lower words are recovered. -/
theorem fixedLengthCount {d L} (xs : List (Rep d L)) (hn : xs.Nodup) :
    xs.length ≤ (((100*paperC+1)*3)*(4*paperC)).toNat := by
  cases xs with
  | nil => simp
  | cons a rest =>
    have hmap : ((a :: rest).map arithmetic).Nodup := hn.map arithmetic (fun _ _ hne he => hne (recover he))
    simpa only [List.length_map] using FixedPair.fixed_pair_count
      (by decide : 1 ≤ paperC) d.mLower a.dPos (radix_pos L)
      (by rw [a.mScale, Int.mul_comm (radix L)])
      d.ratio d.sign (residueBounds d).1 (residueBounds d).2 _ hmap

private theorem occurs {d L} (a : Rep d L) :
    Bridge.OccursAtLength d.side d.n (radix d.top) d.mj d.m d.γ L := by
  have hlen : (d.top-L)+L = d.top := by have := a.fit; omega
  exact ⟨d.top-L, d.D L, a.s, a.t, a.x, a.y, by rw [hlen], a.mScale,
    by have := a.dPos; omega, a.tLower, a.tUpper, by simpa only [hlen] using a.largeWord, a.smallWord, a.accepted, a.sumEq⟩

private theorem uniqueKeys (xs : List Nat) :
    ∃ keys : List Nat, keys.Nodup ∧ ∀ k, k ∈ keys ↔ k ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨keys, hn, he⟩ := ih
    by_cases h : a ∈ keys
    · exact ⟨keys, hn, fun k => by
        rw [List.mem_cons]
        constructor
        · exact fun hk => Or.inr ((he k).1 hk)
        · rintro (rfl|h')
          · exact h
          · exact (he k).2 h'⟩
    · exact ⟨a :: keys, List.nodup_cons.2 ⟨h,hn⟩, fun k => by simp only [List.mem_cons, he]⟩

private def fixedBound := (((100*paperC+1)*3)*(4*paperC)).toNat

private noncomputable def label {d : Context} : ((L : Nat) × Rep d L) → Nat × Nat
  | ⟨L,a⟩ => (L,(FixedPair.code (arithmetic a)).toNat)

private theorem codeBounds {d L} (a : Rep d L) :
    0 ≤ FixedPair.code (arithmetic a) ∧
    FixedPair.code (arithmetic a) < ((100*paperC+1)*3)*(4*paperC) := by
  have hc : 1 ≤ paperC := by decide
  apply FixedPair.code_range _ hc
  exact FixedPair.quotient_bound _ hc d.mLower a.dPos (radix_pos L)
    (by rw [a.mScale, Int.mul_comm (radix L)]) d.ratio d.sign
    (residueBounds d).1 (residueBounds d).2

private theorem labelInjective {d : Context} {x y : (L : Nat) × Rep d L}
    (heq : label x = label y) : x = y := by
  obtain ⟨L,a⟩ := x
  obtain ⟨L',b⟩ := y
  have hL : L = L' := congrArg Prod.fst heq
  subst L'
  have hc : (FixedPair.code (arithmetic a)).toNat = (FixedPair.code (arithmetic b)).toNat :=
    congrArg Prod.snd heq
  have ha := (codeBounds a).1
  have hb := (codeBounds b).1
  have h : arithmetic a = arithmetic b := FixedPair.code_injective (by decide) a.dPos
    d.ratio d.sign (by omega)
  rw [recover h]

/-- Bound for one fixed n,j,orientation,Z after combining every nonexceptional
block pair eᵢ ≤ eⱼ in the nearby class. The short-L and small-D cases are
included. Repetitions cannot inflate the count: the input is a duplicate-free
list of full parameter-and-word representations. -/
theorem nearbyRepresentationCount (d : Context) (xs : List ((L : Nat) × Rep d L))
    (hn : xs.Nodup) :
    xs.length ≤ 168 * (((100*paperC+1)*3)*(4*paperC)).toNat := by
  obtain ⟨keys,hnd,hkeys⟩ := uniqueKeys (xs.map Sigma.fst)
  have hlen : keys.length ≤ 168 := by
    apply Bridge.occurringLengthCount (radix_pos d.top) (by have := d.mjLower; omega)
      d.scale d.ratio d.sign keys hnd
    intro L hL
    obtain ⟨⟨k,r⟩,_,eq⟩ := List.mem_map.1 ((hkeys L).1 hL)
    change k=L at eq
    subst L
    exact occurs r
  let rows := fun L : Nat => (List.range fixedBound).map (fun c => (L,c))
  let cover := keys.flatMap rows
  have hmap : (xs.map label).Nodup := hn.map label (fun _ _ hne he => hne (labelInjective he))
  have hsub : xs.map label ⊆ cover := by
    intro q hq
    obtain ⟨⟨L,r⟩,hm,rfl⟩ := List.mem_map.1 hq
    apply List.mem_flatMap.2
    refine ⟨L, (hkeys L).2 (List.mem_map.2 ⟨⟨L,r⟩,hm,rfl⟩), ?_⟩
    apply List.mem_map.2
    have hb := codeBounds r
    exact ⟨(FixedPair.code (arithmetic r)).toNat,
      List.mem_range.2 (by dsimp [fixedBound]; omega),rfl⟩
  have coverLength (ls : List Nat) : (ls.flatMap rows).length = ls.length*fixedBound := by
    induction ls with
    | nil => simp
    | cons k ls ih => simp [rows, ih, Nat.succ_mul, Nat.add_comm]
  have hle := hmap.length_le_of_subset hsub
  rw [List.length_map, show cover.length = keys.length*fixedBound from coverLength keys] at hle
  exact Nat.le_trans hle (Nat.mul_le_mul_right fixedBound hlen)

end Erdos1145.NearbyCount
