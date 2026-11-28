module

public import Std

@[expose] public section

/-! The four tag tests on the progressions of §3.5–3.6.
The rational-floor normal form follows from a total drift of less than one.
The finite counting argument below uses the first quarter of an exactly
one-period interval. Each permitted slope is injective on that quarter. -/

namespace Erdos1145.CoverageFilter

structure Test where
  slope : Int
  slopes : slope = 1 ∨ slope = -1 ∨ slope = 4 ∨ slope = -4
  cut : Nat
  before : Int
  after : Int

def Test.tag (t : Test) (k : Nat) : Int :=
  t.slope * k + (if k < t.cut then t.before else t.after)

/-- One of five disjoint blocks misses the block occupied by each of four cuts. -/
private theorem choose_block (cuts : List Nat) (h : cuts.length ≤ 4) :
    ∃ j, j < 5 ∧ j ∉ cuts := by
  apply Classical.byContradiction
  intro hn
  have sub : List.range 5 ⊆ cuts := by
    intro j hj
    apply Classical.byContradiction
    intro hmem
    exact hn ⟨j, List.mem_range.mp hj, hmem⟩
  have := List.nodup_range.length_le_of_subset sub
  simp at this
  omega

/-- A test is affine throughout a block of width W if the block of its
cut is elsewhere. This also handles cuts equal to interval endpoints. -/
private theorem affine_on_block (t : Test) {W j : Nat} (hW : 0 < W)
    (hj : j ≠ t.cut / W) :
    ∃ b : Int, ∀ k : Nat, k < W → t.tag (j*W+k) = t.slope * k + b := by
  by_cases h : j < t.cut / W
  · refine ⟨t.slope*(j*W : Nat) + t.before, ?_⟩
    intro k hk
    have h' : (j+1)*W ≤ t.cut := (Nat.le_div_iff_mul_le hW).mp (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    simp only [Test.tag, ite_eq_left (show j*W+k < t.cut by omega), Int.natCast_add]
    grind
  · refine ⟨t.slope*(j*W : Nat) + t.after, ?_⟩
    intro k _
    have h' : t.cut < j*W := (Nat.div_lt_iff_lt_mul hW).mp (by omega)
    simp only [Test.tag, ite_eq_right (show ¬ j*W+k < t.cut by omega), Int.natCast_add]
    grind

/-- Across S consecutive integers all permitted affine tests have distinct
residues modulo 4S. -/
private theorem quarter_injective (t : Test) (b : Int) {S x y : Nat}
    (hx : x < S) (hy : y < S)
    (he : (t.slope*x+b)%(4*(S:Int)) = (t.slope*y+b)%(4*(S:Int))) : x = y := by
  have mod_short {a z N : Int} (h : a%N=z%N)
      (up : a-z < N) (down : z-a < N) : a=z := by
    have half {a z : Int} (az : a ≤ z) (gap : z-a < N) (hm : a%N=z%N) : a=z := by
      have d := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm.symm
      rw [Int.emod_eq_of_lt (by omega) gap] at d
      omega
    by_cases ha : a ≤ z
    · exact half ha down h
    · exact (half (by omega) up h.symm).symm
  have hs := t.slopes
  rcases hs with hs|hs|hs|hs <;> rw [hs] at he <;>
    have h := mod_short he (by omega) (by omega) <;> omega

def rejected (t : Test) (b : Int) (S : Nat) (bad : List Int) : List Nat :=
  (List.range S).filter fun k => decide ((t.slope*k+b)%(4*(S:Int)) ∈ bad)

private theorem rejected_spec (t : Test) (b : Int) (S k : Nat) (bad : List Int) :
    k ∈ rejected t b S bad ↔ k < S ∧ (t.slope*k+b)%(4*(S:Int)) ∈ bad := by
  simp [rejected]

private theorem rejected_count (t : Test) (b : Int) (S : Nat) (bad : List Int) :
    (rejected t b S bad).length ≤ bad.length := by
  let xs := rejected t b S bad
  let f := fun k : Nat => (t.slope*k+b)%(4*(S:Int))
  have hnd : xs.Nodup := List.nodup_range.filter _
  have hmap : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_mem.mpr
    apply hnd.imp
    intro x y hn hx hy he
    exact hn (quarter_injective t b ((rejected_spec ..).mp hx).1
      ((rejected_spec ..).mp hy).1 he)
  have hsub : xs.map f ⊆ bad := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact ((rejected_spec ..).mp hk).2
  simpa [xs] using hmap.length_le_of_subset hsub

/-- Four tag tests on 10L consecutive trial solutions admit a common
survivor in an exactly L-long interval of a common affine run of length
2L, where L=4S. The only density input is an explicit list of rejected
residues with 4 times its length strictly less than S. -/
theorem survivor (a b c d : Test) {S : Nat} (bad : List Int) (density : 4*bad.length < S) :
    ∃ start, start + 8*S ≤ 40*S ∧
      ∃ k, k < 4*S ∧ ∀ t ∈ [a,b,c,d], t.tag (start+k) % (4*(S:Int)) ∉ bad := by
  let W := 8*S
  have hW : 0 < W := by dsimp [W]; omega
  obtain ⟨j, hj, avoid⟩ := choose_block [a.cut/W,b.cut/W,c.cut/W,d.cut/W] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at avoid
  obtain ⟨ba, ha⟩ := affine_on_block a hW avoid.1
  obtain ⟨bb, hb⟩ := affine_on_block b hW avoid.2.1
  obtain ⟨bc, hc⟩ := affine_on_block c hW avoid.2.2.1
  obtain ⟨bd, hd⟩ := affine_on_block d hW avoid.2.2.2
  refine ⟨j*W, ?_, ?_⟩
  · have hu := Nat.mul_le_mul_right W (show j ≤ 4 by omega)
    dsimp [W] at *
    omega
  · let excluded := rejected a ba S bad ++ rejected b bb S bad ++
        rejected c bc S bad ++ rejected d bd S bad
    have short : excluded.length < S := by
      dsimp [excluded]
      simp only [List.length_append]
      have := rejected_count a ba S bad
      have := rejected_count b bb S bad
      have := rejected_count c bc S bad
      have := rejected_count d bd S bad
      omega
    have existsGood : ∃ k, k < S ∧ k ∉ excluded := by
      apply Classical.byContradiction
      intro hn
      have sub : List.range S ⊆ excluded := by
        intro k hk
        apply Classical.byContradiction
        intro hmem
        exact hn ⟨k, List.mem_range.mp hk, hmem⟩
      have := List.nodup_range.length_le_of_subset sub
      simp at this
      omega
    obtain ⟨k, hk, good⟩ := existsGood
    have hkW : k < W := by dsimp [W]; omega
    refine ⟨k, by omega, ?_⟩
    simp only [excluded, List.mem_append, not_or, rejected_spec, hk, true_and] at good
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simpa [ha k hkW] using good.1.1.1
    · simpa [hb k hkW] using good.1.1.2
    · simpa [hc k hkW] using good.1.2
    · simpa [hd k hkW] using good.2

theorem paper_density {bad : List Int} (h : bad.length ≤ 1000 * 3^48) :
    4 * bad.length < 4^48 := by
  have : 4 * (1000 * 3^48) < 4^48 := by decide
  omega

private theorem initial_segment (P : Nat → Prop)
    (down : ∀ i j, i ≤ j → P j → P i) (N : Nat) :
    ∃ cut ≤ N, ∀ k, k < N → (P k ↔ k < cut) := by
  induction N with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ n ih =>
    by_cases last : P n
    · exact ⟨n+1, by omega, fun k hk => ⟨fun _ => hk, fun _ => down k n (by omega) last⟩⟩
    · obtain ⟨cut, hc, h⟩ := ih
      refine ⟨cut, by omega, ?_⟩
      intro k hk
      by_cases old : k < n
      · exact h k old
      · have : k = n := by omega
        subst k
        simp [last, Nat.not_lt.mpr hc]

/-- Exact integer encoding of floor((x + (slope*p+error)*k)/p). -/
structure FloorTest (N : Nat) where
  x : Int
  slope : Int
  slopes : slope = 1 ∨ slope = -1 ∨ slope = 4 ∨ slope = -4
  p : Int
  positive : 0 < p
  error : Int
  driftLower : -p < error*N
  driftUpper : error*N < p

def FloorTest.tag {N : Nat} (t : FloorTest N) (k : Nat) : Int :=
  (t.x + (t.slope*t.p+t.error)*k)/t.p

/-- The full rational floor splits as an integral linear term and a
remainder that changes value at most once along the finite progression. -/
theorem floor_as_test {N : Nat} (t : FloorTest N) :
    ∃ u : Test, ∀ k, k < N → u.tag k = t.tag k := by
  let r := t.x % t.p
  let q := t.x / t.p
  have hp := t.positive
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrp : r < t.p := Int.emod_lt_of_pos _ hp
  have hsplit : r + t.p*q = t.x := Int.emod_add_mul_ediv _ _
  have decomp (k : Nat) :
      t.tag k = (r+t.error*k)/t.p + (q+t.slope*k) := by
    unfold FloorTest.tag
    rw [show t.x+(t.slope*t.p+t.error)*k =
        (r+t.error*k)+(q+t.slope*k)*t.p by grind]
    exact Int.add_mul_ediv_right _ _ (by omega)
  by_cases inc : 0 ≤ t.error
  · let P := fun k : Nat => r+t.error*k < t.p
    have down : ∀ i j, i ≤ j → P j → P i := by
      intro i j h hp'
      have hmul := Int.mul_le_mul_of_nonneg_left (show (i:Int) ≤ j by omega) inc
      dsimp [P] at *
      omega
    obtain ⟨cut, _, hcut⟩ := initial_segment P down N
    refine ⟨⟨t.slope,t.slopes,cut,q,q+1⟩, ?_⟩
    intro k hk
    have he0 := Int.mul_nonneg inc (show 0 ≤ (k:Int) by omega)
    have he := Int.mul_le_mul_of_nonneg_left (show (k:Int) ≤ N by omega) inc
    have hu := t.driftUpper
    rw [decomp]
    by_cases left : k < cut
    · have h := (hcut k hk).mpr left
      dsimp [P] at h
      rw [Int.ediv_eq_zero_of_lt (by omega) h]
      simp [Test.tag, left, Int.add_comm]
    · have h : ¬ P k := fun hf => left ((hcut k hk).mp hf)
      dsimp [P] at h
      have eq1 : (r+t.error*k)/t.p = 1 :=
        (Int.ediv_eq_iff_of_pos hp).mpr (by simp; omega)
      rw [eq1]
      simp [Test.tag,left]
      omega
  · let P := fun k : Nat => 0 ≤ r+t.error*k
    have down : ∀ i j, i ≤ j → P j → P i := by
      intro i j h hp'
      have hmul := Int.mul_le_mul_of_nonpos_left (show t.error ≤ 0 by omega)
        (show (i:Int) ≤ j by omega)
      dsimp [P] at *
      omega
    obtain ⟨cut, _, hcut⟩ := initial_segment P down N
    refine ⟨⟨t.slope,t.slopes,cut,q,q-1⟩, ?_⟩
    intro k hk
    have he0 := Int.mul_nonpos_of_nonpos_of_nonneg (show t.error ≤ 0 by omega)
      (show 0 ≤ (k:Int) by omega)
    have he := Int.mul_le_mul_of_nonpos_left (show t.error ≤ 0 by omega)
      (show (k:Int) ≤ N by omega)
    have hl := t.driftLower
    rw [decomp]
    by_cases left : k < cut
    · have h := (hcut k hk).mpr left
      dsimp [P] at h
      rw [Int.ediv_eq_zero_of_lt h (by omega)]
      simp [Test.tag, left, Int.add_comm]
    · have h : ¬ P k := fun hf => left ((hcut k hk).mp hf)
      dsimp [P] at h
      have eq1 : (r+t.error*k)/t.p = -1 :=
        (Int.ediv_eq_iff_of_pos hp).mpr (by simp; omega)
      rw [eq1]
      simp [Test.tag,left]
      omega

/-- An accepted trial index for four rational floor tests with the
manuscript's permitted slopes and total drift bounds. -/
theorem floor_survivor {S : Nat} (a b c d : FloorTest (40*S))
    (bad : List Int) (density : 4*bad.length < S) :
    ∃ k, k < 40*S ∧ ∀ t ∈ [a,b,c,d], t.tag k % (4*(S:Int)) ∉ bad := by
  obtain ⟨a', ha⟩ := floor_as_test a
  obtain ⟨b', hb⟩ := floor_as_test b
  obtain ⟨c', hc⟩ := floor_as_test c
  obtain ⟨d', hd⟩ := floor_as_test d
  obtain ⟨start, hr, k, hk, ok⟩ := survivor a' b' c' d' bad density
  have hm : start+k < 40*S := by omega
  refine ⟨start+k, hm, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rw [← ha _ hm]; exact ok a' (by simp)
  · rw [← hb _ hm]; exact ok b' (by simp)
  · rw [← hc _ hm]; exact ok c' (by simp)
  · rw [← hd _ hm]; exact ok d' (by simp)

end Erdos1145.CoverageFilter
