import Points

open Filter Finset
namespace BoundedRank

private theorem large_partner_index (f : ℕ → ℕ) (hf : Function.Injective f) (m : ℕ) :
    ∃ j ≤ m, m ≤ f j := by
  by_contra! h
  have image_lt : Set.MapsTo f (range (m+1) : Finset ℕ) (range m : Finset ℕ) := by
    intro i hi
    exact mem_range.mpr (h i (by simpa [Nat.lt_succ_iff] using hi))
  have hc := card_le_card_of_injOn f image_lt hf.injOn
  simp at hc

private theorem rank_upper {ι : Type*} (a b : ι → ℕ)
    (hb : Function.Injective b)
    (hA : (Set.range a).Infinite) (hB : (Set.range b).Infinite)
    {C ε : ℝ} (hc : 0 ≤ C) (he : 0 ≤ ε)
    (gap : ∀ i, (b i : ℝ) ≤ a i + C * (a i : ℝ) ^ ε) :
    ∀ m : ℕ, (Nat.nth (· ∈ Set.range b) m : ℝ) ≤
      Nat.nth (· ∈ Set.range a) m + C * (Nat.nth (· ∈ Set.range a) m : ℝ) ^ ε := by
  classical
  let A := Nat.nth (· ∈ Set.range a)
  let B := Nat.nth (· ∈ Set.range b)
  let i (j : ℕ) := (Nat.nth_mem_of_infinite (p := (· ∈ Set.range a)) hA j).choose
  have ai (j : ℕ) : a (i j) = A j := (Nat.nth_mem_of_infinite (p := (· ∈ Set.range a)) hA j).choose_spec
  let f (j : ℕ) := Nat.count (· ∈ Set.range b) (b (i j))
  have bf (j : ℕ) : B (f j) = b (i j) := Nat.nth_count (show b (i j) ∈ Set.range b from ⟨_,rfl⟩)
  have fi : Function.Injective f := by
    intro j k h
    have eq := hb ((bf j).symm.trans ((congrArg B h).trans (bf k)))
    exact (Nat.nth_strictMono hA).injective ((ai j).symm.trans ((congrArg a eq).trans (ai k)))
  intro m
  obtain ⟨j,hj,hf⟩ := large_partner_index f fi m
  have jle : a (i j) ≤ A m := (ai j).trans_le ((Nat.nth_strictMono hA).monotone hj)
  have mb : B m ≤ b (i j) := ((Nat.nth_strictMono hB).monotone hf).trans_eq (bf j)
  exact (Nat.cast_le.mpr mb).trans ((gap (i j)).trans (add_le_add (Nat.cast_le.mpr jle)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr jle) he) hc)))

/-- Transport a two-sided power bound on a matching to the increasing enumerations. -/
theorem rank_power_of_matching {ι : Type*} (a b : ι → ℕ)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hA : (Set.range a).Infinite) (hB : (Set.range b).Infinite)
    {C ε : ℝ} (hc : 0 ≤ C) (he : 0 ≤ ε)
    (gap : ∀ i, |(a i : ℝ) - b i| ≤ C * (min (a i) (b i) : ℝ) ^ ε) :
    Asymptotics.IsBigO atTop
      (fun m : ℕ => (Nat.nth (· ∈ Set.range a) m : ℝ) - (Nat.nth (· ∈ Set.range b) m : ℝ))
      (fun m : ℕ => (Nat.nth (· ∈ Set.range a) m : ℝ) ^ ε) := by
  have ab := rank_upper a b hb hA hB hc he (by
    intro i
    have h := (abs_le.mp (gap i)).1
    have hp := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_min (by positivity) (by positivity)) (min_le_left (a i : ℝ) (b i)) he) hc
    linarith)
  have ba := rank_upper b a ha hB hA hc he (by
    intro i
    have h := (abs_le.mp (gap i)).2
    have hp := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_min (by positivity) (by positivity)) (min_le_right (a i : ℝ) (b i)) he) hc
    linarith)
  apply Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall ?_)
  intro m
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) ε)]
  apply abs_le.mpr
  constructor
  · linarith [ab m]
  · by_cases h : (Nat.nth (· ∈ Set.range b) m : ℝ) ≤ Nat.nth (· ∈ Set.range a) m
    · have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h he) hc
      linarith [ba m]
    · have hp : 0 ≤ C * (Nat.nth (· ∈ Set.range a) m : ℝ)^ε := by positivity
      linarith

namespace Schedule
/-- The only estimate about the scales used to pass from the selected points to ranks. -/
theorem rank_power (S : Schedule) {ε : ℝ} (he : 0 ≤ ε)
    (hA : S.A.Infinite) (hB : S.B.Infinite)
    (scale : ∀ k, 1 ≤ k → (S.P k : ℝ) ≤ (S.X k : ℝ)^ε) :
    Asymptotics.IsBigO atTop
      (fun m : ℕ => (Nat.nth (· ∈ S.A) m : ℝ) - (Nat.nth (· ∈ S.B) m : ℝ))
      (fun m : ℕ => (Nat.nth (· ∈ S.A) m : ℝ)^ε) := by
  apply rank_power_of_matching _ _ S.injections.1 S.injections.2 hA hB (C := 2) (by norm_num) he
  rintro ⟨k,i,hi⟩
  have hk := (S.mem_candidates.mp (S.mem_retained.mp hi).1).1
  change |(S.a k i : ℝ) - S.b k i| ≤ 2 * (min (S.a k i : ℝ) (S.b k i))^ε
  have hd := S.point_dist hk i
  have h₁ : (S.a k i : ℝ) ≤ S.b k i + 2*(S.P k : ℝ) := by exact_mod_cast hd.1
  have h₂ : (S.b k i : ℝ) ≤ S.a k i + 2*(S.P k : ℝ) := by exact_mod_cast hd.2
  have hp := (scale k hk).trans (Real.rpow_le_rpow (by positivity)
    (le_min (Nat.cast_le.mpr (S.point_lo k i).1) (Nat.cast_le.mpr (S.point_lo k i).2)) he)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Schedule
end BoundedRank
