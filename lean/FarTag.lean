module

public import NearbyWidth

@[expose] public section

/-!
# Detecting the smaller summand in a distant block (§§4.4 and 5.3–4)

The tag is read at position i in the smaller summand x. The larger summand
y has allowed digits below top. All divisions are Euclidean, so the
addition lemma does not need any positivity hypotheses on x or y.
-/
namespace Erdos1145.FarTag

open Erdos1145.NearbyWidth

def digit (n : Int) (k : Nat) : Int := (n / radix k) % 4

def slice (n : Int) (start len : Nat) : Int := (n / radix start) % radix len

/-- A bit belonging to the smaller side occurs in this digit. -/
def Marked (big : Side) (n : Int) (k : Nat) : Prop :=
  match big with
  | .a => digit n k = 2 ∨ digit n k = 3
  | .b => digit n k = 1 ∨ digit n k = 3

private theorem dropMod {k L : Nat} (n : Int) (hk : k < L) :
    digit (n % radix L) k = digit n k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ L by omega)
  have split : radix L = radix (1+d) * radix k := by
    rw [← radix_add]; congr 1; omega
  have dv : (4 : Int) ∣ radix (1+d) := ⟨radix d, radix_add 1 d⟩
  unfold digit
  rw [split, wrappedUpper _ _ _ (radix_pos _), Int.emod_emod_of_dvd _ dv]

theorem digitSlice {k L : Nat} (n : Int) (start : Nat) (hk : k < L) :
    digit (slice n start L) k = digit n (start+k) := by
  unfold slice
  rw [dropMod _ hk]
  unfold digit
  rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt (radix_pos _)), ← radix_add]

private theorem allowedIff {big : Side} {n : Int} {k : Nat} :
    (digit n k = 0 ∨ digit n k = nonzeroDigit big) ↔ ¬Marked big n k := by
  have hlo : 0 ≤ digit n k := Int.emod_nonneg _ (by decide)
  have hhi : digit n k < 4 := Int.emod_lt_of_pos _ (by decide)
  cases big <;> simp only [nonzeroDigit, Marked] <;> omega

/-- Read any consecutive block inside the allowed part of the larger summand. -/
theorem wordSlice {big i K top y} (hy : Word big top (y % radix top))
    (hfit : i+K ≤ top) : Word big K (slice y i K) := by
  have hp := radix_pos K
  refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp, ?_⟩
  intro k hk
  change digit (slice y i K) k = 0 ∨ digit (slice y i K) k = _
  rw [digitSlice _ _ hk, ← dropMod (k := i+k) (L := top) y (by omega)]
  exact hy.2.2 _ (by omega)

private theorem addCarry (x y q : Int) (hq : 0 < q) :
    ∃ c : Int, (c = 0 ∨ c = 1) ∧ (x+y)/q = x/q+y/q+c := by
  let u := x%q+y%q
  let c := u/q
  have x0 := Int.emod_nonneg x (Int.ne_of_gt hq)
  have x1 := Int.emod_lt_of_pos x hq
  have y0 := Int.emod_nonneg y (Int.ne_of_gt hq)
  have y1 := Int.emod_lt_of_pos y hq
  have c0 : 0 ≤ c := Int.ediv_nonneg (by dsimp [u]; omega) (Int.le_of_lt hq)
  have c1 : c < 2 := Int.ediv_lt_of_lt_mul hq (by dsimp [u]; omega)
  refine ⟨c, by omega, ?_⟩
  have eq : x+y = u+(x/q+y/q)*q := by
    rw [Int.add_mul]
    have hx := Int.ediv_mul_add_emod x q
    have hy := Int.ediv_mul_add_emod y q
    dsimp [u]; omega
  rw [eq, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hq)]
  dsimp [c]; omega

/-- An admissible tag forces at least one actual small-side bit in the sum
    in the tag's K-digit window. -/
theorem detectableTag {big K i top C H x y} (hH : x / radix i = H)
    (ha : Admissible K C H) (hy : Word big top (y % radix top)) (hfit : i+K ≤ top) :
    ∃ k, k < K ∧ Marked big (x+y) (i+k) := by
  apply Classical.byContradiction
  intro hnone
  have hp := radix_pos K
  have hs : Word big K (slice (x+y) i K) := by
    refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp, ?_⟩
    intro k hk
    change digit (slice (x+y) i K) k = 0 ∨ digit (slice (x+y) i K) k = _
    rw [digitSlice _ _ hk]
    exact allowedIff.2 fun hm => hnone ⟨k, hk, hm⟩
  obtain ⟨c, hc, hsum⟩ := addCarry x y (radix i) (radix_pos i)
  have forb : Forbidden K (H+c) := by
    refine ⟨big, slice (x+y) i K, slice y i K, hs, wordSlice hy hfit, ?_⟩
    unfold slice
    rw [← Int.sub_emod, hsum, hH]
    congr 1
    omega
  rcases hc with rfl | rfl
  · exact ha.1 (by simpa using forb)
  · exact ha.2.1 forb

/-- The carry from adding x < 4^v cannot propagate through a base-4 digit
    of y with value at most 2. -/
private theorem carryStops {x y : Int} {v : Nat} (hx : 0 ≤ x ∧ x < radix v)
    (hDigit : digit y v ≤ 2) : (x+y) / radix (v+1) = y / radix (v+1) := by
  obtain ⟨c, hc, he⟩ := addCarry x y (radix v) (radix_pos _)
  have xq := Int.ediv_eq_zero_of_lt hx.1 hx.2
  rw [xq, Int.zero_add] at he
  have hpow : radix (v+1) = radix v * 4 := radix_add v 1
  rw [hpow, ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (radix_pos _)),
    ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (radix_pos _)), he]
  have hlo : 0 ≤ digit y v := Int.emod_nonneg _ (by decide)
  have hdiv := Int.ediv_mul_add_emod (y/radix v) 4
  change (y/radix v)%4 ≤ 2 at hDigit
  change 0 ≤ (y/radix v)%4 at hlo
  omega

theorem noMarkerAbove {big top v x y} (hv : v < top) (hx : 0 ≤ x ∧ x < radix v)
    (hy : Word big top (y % radix top)) :
    ∀ k, v < k → k < top → ¬Marked big (x+y) k := by
  have allowed (k) (hk : k < top) : digit y k = 0 ∨ digit y k = nonzeroDigit big := by
    rw [← dropMod y hk]
    exact hy.2.2 _ hk
  have vDigit : digit y v ≤ 2 := by
    have h := allowed v hv
    cases big <;> simp only [nonzeroDigit] at h <;> omega
  have hc := carryStops hx vDigit
  intro k hlow hhigh
  obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le (show v+1 ≤ k by omega)
  have dk : digit (x+y) k = digit y k := by
    unfold digit
    rw [eq, radix_add, ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (radix_pos _)), hc,
      Int.ediv_ediv_of_nonneg (Int.le_of_lt (radix_pos _))]
  apply allowedIff.1
  rw [dk]
  exact allowed k hhigh

def HighestBelow (big : Side) (n : Int) (top ell : Nat) : Prop :=
  ell < top ∧ Marked big n ell ∧ ∀ k, k < top → Marked big n k → k ≤ ell

private theorem greatestBelow {P : Nat → Prop} {top : Nat} (ex : ∃ k, k < top ∧ P k) :
    ∃ ell, ell < top ∧ P ell ∧ ∀ k, k < top → P k → k ≤ ell := by
  induction top with
  | zero => obtain ⟨_, h, _⟩ := ex; omega
  | succ top ih =>
    by_cases h : P top
    · exact ⟨top, by omega, h, fun _ _ _ => by omega⟩
    · have ex' : ∃ k, k < top ∧ P k := by
        obtain ⟨k, hi, hk⟩ := ex
        refine ⟨k, ?_, hk⟩
        by_cases he : k = top
        · exact False.elim (h (he ▸ hk))
        · omega
      obtain ⟨ell, hi, hp, hm⟩ := ih ex'
      refine ⟨ell, by omega, hp, ?_⟩
      intro k hk hpk
      by_cases he : k = top
      · exact False.elim (h (he ▸ hpk))
      · exact hm k (by omega) hpk

/-- Every admissible small term x locates the same highest bit of the fixed
    sum n=x+y within its own interval [i,i+c₀]. -/
theorem highestMarkerLocatesIndex {big K i top c₀ C H x y}
    (hH : x / radix i = H) (ha : Admissible K C H)
    (hy : Word big top (y % radix top)) (hfit : i+K ≤ top)
    (hv : i+c₀ < top) (hx : 0 ≤ x ∧ x < radix (i+c₀)) :
    (∃ ell, HighestBelow big (x+y) top ell) ∧
    ∀ ell, HighestBelow big (x+y) top ell → i ≤ ell ∧ ell ≤ i+c₀ := by
  obtain ⟨k, hk, hm⟩ := detectableTag hH ha hy hfit
  refine ⟨greatestBelow ⟨i+k, by omega, hm⟩, ?_⟩
  intro ell he
  have hlow := he.2.2 (i+k) (by omega) hm
  refine ⟨by omega, ?_⟩
  apply Classical.byContradiction
  intro h
  exact noMarkerAbove hv hx hy ell (by omega) he.1 he.2.1

/-- At fixed sum, orientation and upper-block cutoff, the remaining distant
    indices of §5.3–4 have at most c₀+1 distinct values. This bound is
    independent of the chosen upper coefficient. -/
theorem detectedIndexCount {big K top c₀ C n} (indices : List Nat)
    (hd : indices.Nodup)
    (repr : ∀ i ∈ indices, ∃ x y : Int, x+y = n ∧
      Admissible K C (x / radix i) ∧ Word big top (y % radix top) ∧
      i+K ≤ top ∧ i+c₀ < top ∧ 0 ≤ x ∧ x < radix (i+c₀)) :
    indices.length ≤ c₀+1 := by
  cases indices with
  | nil => simp
  | cons i rest =>
    obtain ⟨x,y,eq,ha,hy,hfit,hv,hx⟩ := repr i (by simp)
    obtain ⟨⟨ell,hell⟩, _⟩ := highestMarkerLocatesIndex (H := x/radix i) rfl ha hy hfit hv hx
    rw [eq] at hell
    have hsub : i :: rest ⊆ List.range' (ell-c₀) (c₀+1) := by
      intro j hj
      obtain ⟨a,b,eq',ha',hy',hf',hv',hx'⟩ := repr j hj
      have loc := (highestMarkerLocatesIndex (H := a/radix j) rfl ha' hy' hf' hv' hx').2
      rw [eq'] at loc
      obtain ⟨lo, hi⟩ := loc ell hell
      exact List.mem_range'.2 ⟨j-(ell-c₀), by omega, by simp; omega⟩
    simpa using hd.length_le_of_subset hsub

/-- Bridge from the small term's physical block to its tag H. In the
    construction P=4^eᵢ, M=mᵢ², x=P*u+d and 4^i=P*M. -/
theorem tagFromBlock {P M u d : Int} (hP : 0 < P) (hd : 0 ≤ d ∧ d < P) :
    (P*u+d)/(P*M) = u/M := by
  rw [← Int.ediv_ediv_of_nonneg (Int.le_of_lt hP), Int.add_comm,
    Int.add_mul_ediv_left _ _ (Int.ne_of_gt hP), Int.ediv_eq_zero_of_lt hd.1 hd.2,
    Int.zero_add]

end Erdos1145.FarTag
