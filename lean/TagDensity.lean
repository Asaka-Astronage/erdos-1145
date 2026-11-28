module

public import NearbyWidth
public import CoverageFilter
public import CoverageSlopes

public section

/-! Cover all rejected tag residues by an explicit list of length ≤ 816·3^K.
Lists can contain repeated and extraneous values. The survivor argument only
requires an upper bound and the implication from rejection to membership. -/
namespace Erdos1145.TagDensity

open NearbyWidth

private def signedWords (a : Int) : Nat → List Int
  | 0 => [0]
  | k+1 =>
    let xs := signedWords a k
    xs.map (4*·-a) ++ xs.map (4*·) ++ xs.map (4*·+a)

private theorem signedLength (a : Int) (k : Nat) : (signedWords a k).length = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [signedWords, ih, Nat.pow_succ]; omega

private theorem signedContains {side k x y} (hx : Word side k x) (hy : Word side k y) :
    x-y ∈ signedWords (nonzeroDigit side) k := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨hx0,hx1,_⟩ := hx
    obtain ⟨hy0,hy1,_⟩ := hy
    change x-y ∈ [0]
    change x < 1 at hx1
    change y < 1 at hy1
    simp; omega
  | succ k ih =>
    have h := ih (wordUpper (s := 1) hx) (wordUpper (s := 1) hy)
    change x/4-y/4 ∈ signedWords (nonzeroDigit side) k at h
    have hdx : x%4 = 0 ∨ x%4 = nonzeroDigit side := by simpa [radix] using hx.2.2 0 (by omega)
    have hdy : y%4 = 0 ∨ y%4 = nonzeroDigit side := by simpa [radix] using hy.2.2 0 (by omega)
    have hxx := Int.ediv_mul_add_emod x 4
    have hyy := Int.ediv_mul_add_emod y 4
    simp only [signedWords, List.mem_append, List.mem_map]
    rcases hdx with h₁|h₁ <;> rcases hdy with h₂|h₂
    · exact Or.inl (Or.inr ⟨_,h, by omega⟩)
    · exact Or.inl (Or.inl ⟨_,h, by omega⟩)
    · exact Or.inr ⟨_,h, by omega⟩
    · exact Or.inl (Or.inr ⟨_,h, by omega⟩)

private def residues (k : Nat) :=
  (signedWords 1 k ++ signedWords 2 k).map (· % radix k)

private theorem residueLength (k : Nat) : (residues k).length = 2*3^k := by
  simp [residues, signedLength]; omega

private theorem containsForbidden {k x} (h : Forbidden k x) : x%radix k ∈ residues k := by
  obtain ⟨s,a,b,ha,hb,hv⟩ := h
  apply List.mem_map.mpr
  refine ⟨a-b, ?_, hv⟩
  have hmem := signedContains ha hb
  cases s with
  | a => exact List.mem_append.mpr (Or.inl hmem)
  | b => exact List.mem_append.mpr (Or.inr hmem)

private def preimages (k limit : Nat) (inv : Int → Int) (shift : Int) :=
  (List.range limit).flatMap fun (q : Nat) =>
    (residues k).map fun r => inv ((r-shift)%radix k+(q:Int)*radix k)

private theorem uniformLength {α β} (xs : List α) (f : α → List β) (N : Nat)
    (hf : ∀ x, (f x).length = N) : (xs.flatMap f).length = xs.length*N := by
  induction xs with
  | nil => simp
  | cons a l ih => simp [ih,hf,Nat.succ_mul,Nat.add_comm]

private theorem preimageLength (k limit : Nat) (inv : Int → Int) (shift : Int) :
    (preimages k limit inv shift).length = limit*(2*3^k) := by
  unfold preimages
  rw [uniformLength _ _ (2*3^k) (by intro; simp [residueLength]), List.length_range]

private theorem memPreimage {k limit H shift : _} {f inv : Int → Int}
    (inverse : inv (f H) = H) (lo : 0 ≤ f H) (hi : f H < (limit:Nat)*radix k)
    (bad : Forbidden k (f H+shift)) : H ∈ preimages k limit inv shift := by
  let S := radix k
  have hp := radix_pos k
  let q := f H / S
  have hq0 : 0 ≤ q := Int.ediv_nonneg lo (Int.le_of_lt hp)
  have hq1 : q < limit := (Int.ediv_lt_iff_lt_mul hp).2 hi
  apply List.mem_flatMap.mpr
  refine ⟨q.toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  refine ⟨_, containsForbidden bad, ?_⟩
  have hr : ((f H+shift)%S-shift)%S = f H%S := by
    rw [Int.emod_sub_emod]; congr 1; omega
  change inv (((f H+shift)%S-shift)%S + (q.toNat : Int)*S) = H
  rw [hr, Int.toNat_of_nonneg hq0]
  dsimp [q]
  rwa [Int.emod_add_ediv_mul]

private def shifts := (List.range 25).map (fun (i : Nat) => (i : Int)-12)

private def scaleCover (k : Nat) (C z : Int) :=
  shifts.flatMap fun η => preimages k 8 (fun y => (z*y+z)/(z+1)) (-C+η)

def rejectionCover (k : Nat) (C : Int) :=
  preimages k 4 id 0 ++ preimages k 4 id 1 ++ scaleCover k C 1 ++ scaleCover k C 4

theorem coverLength (k : Nat) (C : Int) : (rejectionCover k C).length = 816*3^k := by
  have hs (z : Int) : (scaleCover k C z).length = 25*(8*(2*3^k)) := by
    unfold scaleCover
    rw [uniformLength _ _ _ (fun _ => preimageLength ..)]
    simp [shifts]
  simp only [rejectionCover,List.length_append,hs,preimageLength]
  omega

private theorem congrForbidden (k : Nat) {x y : Int}
    (h : x%radix k = y%radix k) : Forbidden k x ↔ Forbidden k y := by
  unfold Forbidden; rw [h]

private theorem periodic (k : Nat) (C H : Int) :
    Admissible k C (H%(4*radix k)) ↔ Admissible k C H := by
  let P := 4*radix k
  let x := H%P
  let q := H/P
  have split : x+P*q = H := Int.emod_add_mul_ediv H P
  have offset (a : Int) : (H+a)%radix k = (x+a)%radix k := by
    have eq : H+a = (x+a)+radix k*(4*q) := by rw [←split]; dsimp [P]; grind only
    rw [eq, Int.add_mul_emod_self_left]
  have scaled (z η : Int) (hz : z=1 ∨ z=4) :
      ((z+1)*H/z-C+η)%radix k = ((z+1)*x/z-C+η)%radix k := by
    rcases hz with rfl|rfl
    · simp only [Int.reduceAdd, Int.ediv_one]
      have eq : 2*H-C+η = (2*x-C+η)+radix k*(8*q) := by rw [←split]; dsimp [P]; grind only
      rw [eq, Int.add_mul_emod_self_left]
    · have eq : (4+1)*H = (4+1)*x+4*(radix k*(5*q)) := by rw [←split]; dsimp [P]; grind only
      rw [eq, Int.add_mul_ediv_left _ _ (by decide : (4:Int) ≠ 0)]
      have eq' : (4+1)*x/4+radix k*(5*q)-C+η = ((4+1)*x/4-C+η)+radix k*(5*q) := by omega
      rw [eq', Int.add_mul_emod_self_left]
  have h0 := congrForbidden k (by simpa using offset 0)
  have h1 := congrForbidden k (offset 1)
  change Admissible k C x ↔ Admissible k C H
  unfold Admissible
  rw [h0,h1]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h z hz η hη hη' => mt (congrForbidden k (scaled z η hz)).mp (h z hz η hη hη'),
     fun h z hz η hη hη' => mt (congrForbidden k (scaled z η hz)).mpr (h z hz η hη hη')⟩

/-- Avoiding this finite cover guarantees all the tag tests in §1. -/
theorem admissible_of_outside (k : Nat) (C H : Int)
    (hout : H%(4*radix k) ∉ rejectionCover k C) : Admissible k C H := by
  apply (periodic k C H).mp
  let S := radix k
  let x := H%(4*S)
  have hS := radix_pos k
  have hp : 0 < 4*S := by dsimp [S]; omega
  have hx0 : 0 ≤ x := Int.emod_nonneg _ (by omega : 4*S ≠ 0)
  have hx1 : x < 4*S := Int.emod_lt_of_pos _ hp
  change x ∉ rejectionCover k C at hout
  simp only [rejectionCover, List.mem_append, not_or] at hout
  obtain ⟨⟨⟨h0,h1⟩,hz1⟩,hz4⟩ := hout
  constructor
  · intro bad
    apply h0
    exact memPreimage (f := id) (shift := 0) rfl hx0 hx1 (by simpa using bad)
  constructor
  · intro bad
    apply h1
    exact memPreimage (f := id) (shift := 1) rfl hx0 hx1 bad
  · intro z hz η lo hi bad
    have hzout : x ∉ scaleCover k C z := by rcases hz with rfl|rfl <;> assumption
    apply hzout
    apply List.mem_flatMap.mpr
    have hshift : η ∈ shifts := by
      exact List.mem_map.mpr ⟨(η+12).toNat,List.mem_range.mpr (by omega),by omega⟩
    refine ⟨η, hshift, ?_⟩
    let f := fun y : Int => (z+1)*y/z
    apply memPreimage (f := f)
    · dsimp [f]; rcases hz with rfl|rfl <;> omega
    · dsimp [f]; rcases hz with rfl|rfl <;> omega
    · change (z+1)*x/z < 8*S
      rcases hz with rfl|rfl <;> omega
    · change Forbidden k (f x+(-C+η))
      apply (congrForbidden k (x := ((z+1)*x/z-C+η)) (by dsimp [f]; congr 1; omega)).mp
      exact bad

/-- The four concrete tags have a simultaneous survivor. This uses the
actual forbidden digit masks and the paper's K,C, not a supplied list or
an assumed density bound. The input test records the exact signed drift. -/
theorem admissibleTrial (a b c d : CoverageFilter.FloorTest (40*4^48)) :
    ∃ k, k < 40*4^48 ∧ ∀ t ∈ [a,b,c,d], Admissible 48 paperC (t.tag k) := by
  let bad := rejectionCover 48 paperC
  have hlen : bad.length ≤ 1000*3^48 := by rw [show bad.length = _ from coverLength ..]; decide
  obtain ⟨k,hk,h⟩ := CoverageFilter.floor_survivor a b c d bad (CoverageFilter.paper_density hlen)
  exact ⟨k,hk,fun t ht => admissible_of_outside 48 paperC _ (h t ht)⟩

/-- Raw tag numerators from the stride table in the manuscript. The offset
includes the starting coefficient and starting parameter of a progression. -/
structure TrialRow where
  row : CoverageSlopes.Row
  m : Int
  signA : Int
  signB : Int
  direction : Int
  offset : Int
  minWidth : 2^1001 ≤ m
  sign₁ : signA=1 ∨ signA= -1
  sign₂ : signB=1 ∨ signB= -1
  signedDirection : direction=1 ∨ direction= -1

@[expose] def rawTag (t : TrialRow) (k : Nat) : Int :=
  let v := CoverageSlopes.coefficients t.row t.m t.signA t.signB
  (t.offset+t.direction*v.1*k)/(v.2.2*t.m*t.m)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
private def toTest (t : TrialRow) : CoverageFilter.FloorTest (40*4^48) :=
  CoverageSlopes.asFloorTest t.row t.m t.signA t.signB t.direction t.offset _
    (Int.lt_of_lt_of_le (by decide : 16*(((40*4^48 : Nat) : Int)) < 2^1001) t.minWidth)
    t.sign₁ t.sign₂ t.signedDirection

/-- No drift or density hypotheses remain: for four rows of the actual
stride table, all four raw tags are admissible at some common trial. -/
theorem retainedTrial (a b c d : TrialRow) :
    ∃ k, k < 40*4^48 ∧ ∀ t ∈ [a,b,c,d], Admissible 48 paperC (rawTag t k) := by
  obtain ⟨k,hk,h⟩ := admissibleTrial (toTest a) (toTest b) (toTest c) (toTest d)
  refine ⟨k,hk,?_⟩
  intro t ht
  have heq : (toTest t).tag k = rawTag t k := CoverageSlopes.tag_value ..
  rw [← heq]
  apply h
  simpa using List.mem_map_of_mem (f := toTest) ht

end Erdos1145.TagDensity
