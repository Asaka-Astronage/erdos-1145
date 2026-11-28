import Mathlib

open Finset

namespace BoundedRank

noncomputable def sumPairs {G : Type*} [Add G] (C : Finset G) (z : G) : Finset (G × G) := by
  classical
  exact (C ×ˢ C).filter fun x => x.1 + x.2 = z

@[simp] theorem mem_sumPairs {G : Type*} [Add G] {C : Finset G} {z : G} {x : G × G} :
    x ∈ sumPairs C z ↔ x.1 ∈ C ∧ x.2 ∈ C ∧ x.1 + x.2 = z := by
  classical
  simp [sumPairs, and_assoc]

noncomputable def fiber {X Y : Type*} (C : Finset X) (f : X → Y) (y : Y) : Finset X := by
  classical
  exact C.filter fun x => f x = y

@[simp] theorem mem_fiber {X Y : Type*} {C : Finset X} {f : X → Y} {y : Y} {x : X} :
    x ∈ fiber C f y ↔ x ∈ C ∧ f x = y := by
  classical
  simp [fiber]

/-- Ordered cyclic self-sums and both CRT coordinate occupancies. -/
def IsAuxiliaryBasis {D E : ℕ} (h : D.Coprime E)
    (C : Finset (ZMod (D * E))) (Kf J : ℕ) : Prop :=
  (∀ z, 1 ≤ (sumPairs C z).card ∧ (sumPairs C z).card ≤ Kf) ∧
    (∀ r : ZMod D, (fiber C (fun x => (ZMod.chineseRemainder h x).1) r).card ≤ J) ∧
    (∀ r : ZMod E, (fiber C (fun x => (ZMod.chineseRemainder h x).2) r).card ≤ J)

section Field

variable {F : Type*} [Field F] [Fintype F]

/-- A fixed coefficient pair contributes at most two ordered representations
when the coefficients do not sum to zero. The second abscissa is `u - x`. -/
theorem quadratic_fiber (a b u v : F) (h : a + b ≠ 0) :
    (fiber (univ : Finset F) (fun x => a * x ^ 2 + b * (u - x) ^ 2) v).card ≤ 2 := by
  classical
  let S := fiber (univ : Finset F) (fun x => a * x ^ 2 + b * (u - x) ^ 2) v
  change S.card ≤ 2
  by_cases he : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := he
    have hx₀' : a * x₀ ^ 2 + b * (u - x₀) ^ 2 = v := (mem_fiber.mp hx₀).2
    apply le_trans (Finset.card_le_card (t := {x₀, 2*b*u/(a+b)-x₀}) ?_) card_le_two
    intro x hx
    have hx' : a * x ^ 2 + b * (u - x) ^ 2 = v := (mem_fiber.mp hx).2
    have hf : (x - x₀) * ((a+b) * (x+x₀) - 2*b*u) = 0 := by
      linear_combination hx' - hx₀'
    rcases mul_eq_zero.mp hf with hel | her
    · simp [sub_eq_zero.mp hel]
    · have heq : x + x₀ = 2*b*u/(a+b) := by
        apply (eq_div_iff h).2
        simpa [mul_comm (x+x₀)] using sub_eq_zero.mp her
      exact mem_insert_of_mem (mem_singleton.mpr (eq_sub_of_add_eq heq))
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp

private theorem two_nonsquares_mul {x y : F} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x * y) := by
  classical
  have hx0 : x ≠ 0 := fun e => hx (e ▸ IsSquare.zero)
  have hy0 : y ≠ 0 := fun e => hy (e ▸ IsSquare.zero)
  apply (quadraticChar_one_iff_isSquare (mul_ne_zero hx0 hy0)).mp
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy]
  norm_num

/-- The two completed-square images cover the full field. -/
theorem parabolas_cover (η : F) (hη : ¬ IsSquare η) (h₁ : 1 + η ≠ 0)
    (h₂ : (2 : F) ≠ 0) (u v : F) :
    let b := 2 * η / (1 + η)
    (∃ x y, x + y = u ∧ x^2 + η*y^2 = v) ∨
      (∃ x y, x + y = u ∧ b*x^2 + b*y^2 = v) := by
  classical
  let b := 2 * η / (1 + η)
  let center := η * u^2 / (1 + η)
  let w := (v - center) / (1 + η)
  have hη0 : η ≠ 0 := fun e => hη (e ▸ IsSquare.zero)
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero h₂ hη0) h₁
  change (∃ x y, x + y = u ∧ x^2 + η*y^2 = v) ∨
      (∃ x y, x + y = u ∧ b*x^2 + b*y^2 = v)
  by_cases hs : IsSquare w
  · left
    obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq w).mp hs
    let x := z + η * u / (1 + η)
    refine ⟨x, u - x, by ring, ?_⟩
    have hv : v = center + (1+η)*z^2 := by
      have he : (v - center) / (1+η) = z^2 := hz
      have := (div_eq_iff h₁).mp he
      linear_combination this
    rw [hv]
    dsimp [x, center]
    field_simp
    ring
  · right
    let ratio := (1+η)/(2*b)
    have hratio : ¬ IsSquare ratio := by
      intro hsq
      have hmul : ratio * η = ((1+η)/2)^2 := by
        dsimp [ratio, b]
        field_simp
      have hq : ratio ≠ 0 := div_ne_zero h₁ (mul_ne_zero h₂ hb)
      have he : η = ((1+η)/2)^2 / ratio := (eq_div_iff hq).mpr (by rwa [mul_comm])
      apply hη
      rw [he]
      exact (IsSquare.sq _).div hsq
    have hws := two_nonsquares_mul hs hratio
    obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq (w*ratio)).mp hws
    let x := z + u/2
    refine ⟨x, u - x, by ring, ?_⟩
    have hv : v = center + (2*b)*z^2 := by
      have he : (v - center) / (2*b) = z^2 := by
        rw [← hz]
        dsimp [w, ratio]
        field_simp
      have := (div_eq_iff (mul_ne_zero h₂ hb)).mp he
      linear_combination this
    rw [hv]
    dsimp [x, center, b]
    field_simp
    ring

end Field

/-- Bertrand's postulate with the explicit lower bound needed for the
three exclusions on the nonsquare. -/
theorem prime_window (D E : ℕ) (hD : 16 ≤ D) (hE : 16 ≤ E) :
    ∃ R : ℕ, R.Prime ∧ 11 ≤ R ∧ 2 * R > min D E ∧ R ≤ min D E := by
  let m := min D E
  have hm : 16 ≤ m := le_min hD hE
  obtain ⟨R, hR, hgt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  refine ⟨R, hR, ?_, by omega, by omega⟩
  have h8 : 8 < R := by omega
  by_contra! h11
  have : R = 9 ∨ R = 10 := by omega
  rcases this with rfl | rfl <;> norm_num at hR

end BoundedRank

namespace BoundedRank

private theorem exists_nonsquare_avoiding {R : ℕ} [Fact R.Prime] (hR : 11 ≤ R)
    (a b c : ZMod R) :
    ∃ η : ZMod R, ¬ IsSquare η ∧ η ≠ a ∧ η ≠ b ∧ η ≠ c := by
  classical
  have hchar : ringChar (ZMod R) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hchar
  have hν0 : ν ≠ 0 := fun he => hν (he ▸ IsSquare.zero)
  let S : Finset ℕ := Icc 1 4
  let f (i : ℕ) : ZMod R := ν * (i : ZMod R)^2
  have hsquare {i : ℕ} (hi : i ∈ S) : ¬ IsSquare (f i) := by
    have hi' := mem_Icc.mp hi
    have hne : (i : ZMod R) ≠ 0 := by
      intro hzero
      have hval := ZMod.val_natCast_of_lt (n := R) (a := i) (by omega)
      rw [hzero, ZMod.val_zero] at hval
      omega
    intro hsq
    have hsq' := hsq.div (IsSquare.sq (i : ZMod R))
    apply hν
    simpa [f, hne] using hsq'
  have hinj : Set.InjOn f S := by
    intro i hi j hj hij
    have hi' := mem_Icc.mp (show i ∈ S from hi)
    have hj' := mem_Icc.mp (show j ∈ S from hj)
    have hij' : (i : ZMod R)^2 = (j : ZMod R)^2 := mul_left_cancel₀ hν0 hij
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij' with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    · have hsum : ((i+j : ℕ) : ZMod R) = 0 := by
        push_cast
        rw [h, neg_add_cancel]
      have hv := ZMod.val_natCast_of_lt (n := R) (a := i+j) (by omega)
      rw [hsum, ZMod.val_zero] at hv
      omega
  by_contra! h
  have hsubset : S.image f ⊆ {a, b, c} := by
    intro η hη
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hη
    by_cases ha : f i = a
    · simp [ha]
    by_cases hb : f i = b
    · simp [hb]
    simp [h (f i) (hsquare hi) ha hb]
  have hc := card_le_card hsubset
  rw [card_image_of_injOn hinj] at hc
  have hc' : ({a, b, c} : Finset (ZMod R)).card ≤ 3 := card_le_three
  have hS : S.card = 4 := by decide
  omega

/-- The actual three coefficients used in the paper, with every hypothesis
needed for coverage and the per-chart multiplicity bound. -/
theorem prime_field_charts {R : ℕ} [Fact R.Prime] (hR : 11 ≤ R) :
    ∃ C : Finset (ZMod R), C.card ≤ 3 ∧
      (∀ a ∈ C, a ≠ 0) ∧ (∀ a ∈ C, ∀ b ∈ C, a + b ≠ 0) ∧
      ∀ u v : ZMod R, ∃ a ∈ C, ∃ b ∈ C, ∃ x y : ZMod R,
        x + y = u ∧ a*x^2 + b*y^2 = v := by
  classical
  have h₂ : (2 : ZMod R) ≠ 0 := by
    have h : (2 : ZMod R).val = 2 := by
      exact ZMod.val_natCast_of_lt (n := R) (a := 2) (by omega)
    intro hzero
    rw [hzero, ZMod.val_zero] at h
    omega
  have h₃ : (3 : ZMod R) ≠ 0 := by
    have h : (3 : ZMod R).val = 3 := by
      exact ZMod.val_natCast_of_lt (n := R) (a := 3) (by omega)
    intro hzero
    rw [hzero, ZMod.val_zero] at h
    omega
  obtain ⟨η, hη, he₁, he₂, he₃⟩ :=
    exists_nonsquare_avoiding hR (-1) (-(1 : ZMod R)/3) (-3)
  have hη0 : η ≠ 0 := fun e => hη (e ▸ IsSquare.zero)
  have h₁ : 1 + η ≠ 0 := by
    intro h
    apply he₁
    linear_combination h
  let b := 2 * η / (1 + η)
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero h₂ hη0) h₁
  have h₁b : 1 + b ≠ 0 := by
    intro h
    apply he₂
    apply (eq_div_iff h₃).2
    dsimp [b] at h
    field_simp at h
    linear_combination h
  have hηb : η + b ≠ 0 := by
    intro h
    apply he₃
    dsimp [b] at h
    field_simp at h
    have h' : η * (η + 3) = 0 := by linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left hη0
    linear_combination h''
  let C : Finset (ZMod R) := {1, η, b}
  refine ⟨C, card_le_three, ?_, ?_, ?_⟩
  · intro a ha
    have h : a = 1 ∨ a = η ∨ a = b := by simpa [C] using ha
    rcases h with rfl | rfl | rfl
    · exact one_ne_zero
    · exact hη0
    · exact hb
  · intro a ha d hd
    have ha' : a = 1 ∨ a = η ∨ a = b := by simpa [C] using ha
    have hd' : d = 1 ∨ d = η ∨ d = b := by simpa [C] using hd
    rcases ha' with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl
    · simpa [one_add_one_eq_two] using h₂
    · exact h₁
    · exact h₁b
    · simpa [add_comm] using h₁
    · simpa [two_mul] using mul_ne_zero h₂ hη0
    · exact hηb
    · simpa [add_comm] using h₁b
    · simpa [add_comm] using hηb
    · simpa [two_mul] using mul_ne_zero h₂ hb
  · intro u v
    rcases parabolas_cover η hη h₁ h₂ u v with ⟨x, y, hxy, hv⟩ | ⟨x, y, hxy, hv⟩
    · exact ⟨1, by simp [C], η, by simp [C], x, y, hxy, by simpa using hv⟩
    · exact ⟨b, by simp [C], b, by simp [C], x, y, hxy, hv⟩

end BoundedRank

namespace BoundedRank

private def shifts (R N : ℕ) : Finset ℤ :=
  Icc (-1 : ℤ) (((N-1)/R : ℕ) : ℤ)

private theorem zero_mem_shifts (R N : ℕ) : 0 ∈ shifts R N := by
  exact mem_Icc.mpr ⟨by decide, Int.natCast_nonneg _⟩

private theorem shift_card {R N m : ℕ} (hR : 0 < R) (hN : 0 < N) (h : N ≤ m * R) :
    (shifts R N).card ≤ m+1 := by
  have hd : (N-1)/R < m :=
    (Nat.div_lt_iff_lt_mul hR).2 (by omega)
  rw [shifts, Int.card_Icc, sub_neg_eq_add]
  have hcast : (↑((N - 1) / R) + (1 : ℤ) + 1).toNat = (N - 1) / R + 1 + 1 := by
    norm_cast
  rw [hcast]
  omega

private theorem capture_shift {R N x y z : ℕ}
    (hR : 0 < R) (hx : x < R) (hy : y < R) (hz : z < N)
    (hs : (↑(x+y) : ZMod R) = (z : ZMod R)) :
    ∃ i ∈ shifts R N, (x : ℤ) + (y : ℤ) + (R : ℤ)*i = z := by
  have hd : (R : ℤ) ∣ (z : ℤ) - ((x+y : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp
      (Int.natCast_modEq_iff.mpr (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp hs))
  obtain ⟨i, hi⟩ := hd
  push_cast at hi
  have hp : 0 < (R : ℤ) := by exact_mod_cast hR
  refine ⟨i, mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩
  · by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show i ≤ -2 by omega) hp.le
    nlinarith
  · have hh : i * (R : ℤ) ≤ ((N-1 : ℕ) : ℤ) := by rw [mul_comm, ← hi]; omega
    have hj := (Int.le_ediv_iff_mul_le hp).2 hh
    exact_mod_cast hj

private theorem two_raw_sums {N s : ℕ} [NeZero N] (hs : s < 2*N)
    (z : ZMod N) (h : (s : ZMod N) = z) :
    s ∈ ({z.val, z.val+N} : Finset ℕ) := by
  have hm := congrArg ZMod.val h
  rw [ZMod.val_natCast] at hm
  have hd : s/N < 2 := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos N)).2
    simpa [Nat.mul_comm] using hs
  have he := Nat.mod_add_div s N
  have dichotomy (a : ℕ) (h : a < 2) : a = 0 ∨ a = 1 := by omega
  have hn := dichotomy (s/N) hd
  rcases hn with hn | hn <;> rw [hm, hn] at he <;> simp_all

private abbrev Chart (R : ℕ) := ZMod R × ℤ × ℤ

private def chartPoint {R D E : ℕ} (k : Chart R) (x : ZMod R) : ZMod D × ZMod E :=
  ((x.val : ZMod D) + ((R : ℤ)*k.2.1 : ℤ),
     ((k.1*x^2).val : ZMod E) + ((R : ℤ)*k.2.2 : ℤ))

private noncomputable def pointsOf {R D E : ℕ} [NeZero R] (k : Chart R) :
    Finset (ZMod D × ZMod E) := by
  classical
  exact (univ : Finset (ZMod R)).image (chartPoint k)

private theorem val_of_small_cast {N i : ℕ} (h : i < N) (z : ZMod N)
    (he : (i : ZMod N) = z) : i = z.val := by
  simpa [ZMod.val_natCast_of_lt h] using congrArg ZMod.val he

private theorem first_fiber_of_chart {R D E : ℕ} [NeZero R] [NeZero D]
    (hD : R ≤ D) (k : Chart R) (z : ZMod D) :
    (fiber (pointsOf (D := D) (E := E) k) Prod.fst z).card ≤ 2 := by
  classical
  let x₀ : ZMod R := ((z - (((R : ℤ)*k.2.1 : ℤ) : ZMod D)).val : ZMod R)
  apply le_trans (card_le_card_of_surjOn (chartPoint k) (s := {x₀}) ?_)
  · simp
  intro p hp
  obtain ⟨hpt, hz⟩ := mem_fiber.mp hp
  obtain ⟨x, -, rfl⟩ := mem_image.mp hpt
  have h : (x.val : ZMod D) = z - ((R : ℤ)*k.2.1 : ℤ) := eq_sub_of_add_eq hz
  have he : x = x₀ := by
    have hv := val_of_small_cast (x.val_lt.trans_le hD) _ h
    dsimp [x₀]
    rw [← hv, ZMod.natCast_zmod_val]
  refine ⟨x, ?_, rfl⟩
  simpa using he

private theorem second_fiber_of_chart {R D E : ℕ} [Fact R.Prime] [NeZero E]
    (hE : R ≤ E) (k : Chart R) (hk : k.1 ≠ 0) (z : ZMod E) :
    (fiber (pointsOf (D := D) (E := E) k) Prod.snd z).card ≤ 2 := by
  classical
  let v : ZMod R := ((z - (((R : ℤ)*k.2.2 : ℤ) : ZMod E)).val : ZMod R)
  let s := fiber (univ : Finset (ZMod R)) (fun x => k.1*x^2) v
  have hc : s.card ≤ 2 := by
    simpa [s] using quadratic_fiber k.1 0 0 v (by simpa using hk)
  apply le_trans (card_le_card_of_surjOn (chartPoint k) (s := s) ?_) hc
  intro p hp
  obtain ⟨hpt, hz⟩ := mem_fiber.mp hp
  obtain ⟨x, -, rfl⟩ := mem_image.mp hpt
  have h : ((k.1*x^2).val : ZMod E) = z - ((R : ℤ)*k.2.2 : ℤ) :=
    eq_sub_of_add_eq hz
  have hv := val_of_small_cast ((k.1*x^2).val_lt.trans_le hE) _ h
  refine ⟨x, mem_fiber.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  dsimp [v]
  rw [← hv, ZMod.natCast_zmod_val]

end BoundedRank

namespace BoundedRank

private noncomputable def crossPairs {G : Type*} [Add G] (A B : Finset G) (z : G) :
    Finset (G × G) := by
  classical
  exact (A ×ˢ B).filter fun x => x.1 + x.2 = z

@[simp] private theorem mem_crossPairs {G : Type*} [Add G] {A B : Finset G} {z : G}
    {x : G × G} :
    x ∈ crossPairs A B z ↔ x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 = z := by
  classical
  simp [crossPairs, and_assoc]

private def rawSums {R : ℕ} (a b : ZMod R) (xy : ZMod R × ZMod R) : ℕ × ℕ :=
  (xy.1.val + xy.2.val, (a*xy.1^2).val + (b*xy.2^2).val)

private theorem raw_fiber {R : ℕ} [Fact R.Prime] (a b : ZMod R)
    (hab : a + b ≠ 0) (r : ℕ × ℕ) (S : Finset (ZMod R × ZMod R)) :
    (fiber S (rawSums a b) r).card ≤ 2 := by
  classical
  let u : ZMod R := r.1
  let v : ZMod R := r.2
  let T := fiber (univ : Finset (ZMod R)) (fun x => a*x^2+b*(u-x)^2) v
  have translate {xy : ZMod R × ZMod R} (hxy : xy ∈ fiber S (rawSums a b) r) :
      xy.1 + xy.2 = u ∧ a*xy.1^2 + b*xy.2^2 = v := by
    have hr := (mem_fiber.mp hxy).2
    have hf : xy.1.val + xy.2.val = r.1 := congrArg Prod.fst hr
    have hs : (a*xy.1^2).val + (b*xy.2^2).val = r.2 := congrArg Prod.snd hr
    exact ⟨by simpa [u, Nat.cast_add, ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ => (n : ZMod R)) hf,
      by simpa [v, Nat.cast_add, ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ => (n : ZMod R)) hs⟩
  apply (card_le_card_of_injOn Prod.fst (t := T) ?_ ?_).trans
    (quadratic_fiber a b u v hab)
  · intro xy hxy
    obtain ⟨hu, hv⟩ := translate hxy
    have hh : u - xy.1 = xy.2 := by rw [← hu, add_comm, add_sub_cancel_right]
    exact mem_fiber.mpr ⟨mem_univ _, by rwa [hh]⟩
  · intro xy hxy xy' hxy' he
    have hu := (translate hxy).1
    have hu' := (translate hxy').1
    rw [he, ← hu'] at hu
    exact Prod.ext he (add_left_cancel hu)

private theorem chart_pair_bound {R D E : ℕ} [Fact R.Prime] [NeZero D] [NeZero E]
    (hD : R ≤ D) (hE : R ≤ E) (a b : Chart R) (hab : a.1 + b.1 ≠ 0)
    (z : ZMod D × ZMod E) :
    (crossPairs (pointsOf a) (pointsOf b) z).card ≤ 8 := by
  classical
  let k : ZMod R × ZMod R → (ZMod D × ZMod E) × (ZMod D × ZMod E) :=
    fun xy => (chartPoint a xy.1, chartPoint b xy.2)
  let S := (univ : Finset (ZMod R × ZMod R)).filter fun xy => (k xy).1 + (k xy).2 = z
  have hs : (crossPairs (pointsOf a) (pointsOf b) z).card ≤ S.card := by
    apply card_le_card_of_surjOn k
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, h⟩ := mem_crossPairs.mp hp
    obtain ⟨x', -, rfl⟩ := mem_image.mp hx
    obtain ⟨y', -, rfl⟩ := mem_image.mp hy
    exact ⟨(x', y'), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  let dz : ZMod D := z.1 - (((R : ℤ)*a.2.1 + (R : ℤ)*b.2.1 : ℤ) : ZMod D)
  let ez : ZMod E := z.2 - (((R : ℤ)*a.2.2 + (R : ℤ)*b.2.2 : ℤ) : ZMod E)
  let Carries : Finset (ℕ × ℕ) :=
    ({dz.val, dz.val+D} : Finset ℕ) ×ˢ ({ez.val, ez.val+E} : Finset ℕ)
  have hcarry : Set.MapsTo (rawSums a.1 b.1) S Carries := by
    intro xy hxy
    have ht := (mem_filter.mp hxy).2
    have h₁ := congrArg Prod.fst ht
    have h₂ := congrArg Prod.snd ht
    have hf : (↑(rawSums a.1 b.1 xy).1 : ZMod D) = dz := by
      dsimp [k, chartPoint] at h₁
      dsimp [dz, rawSums]
      push_cast at h₁ ⊢
      linear_combination h₁
    have hg : (↑(rawSums a.1 b.1 xy).2 : ZMod E) = ez := by
      dsimp [k, chartPoint] at h₂
      dsimp [ez, rawSums]
      push_cast at h₂ ⊢
      linear_combination h₂
    apply mem_product.mpr
    refine ⟨two_raw_sums ?_ dz hf, two_raw_sums ?_ ez hg⟩
    · dsimp [rawSums]
      have h₁ := xy.1.val_lt
      have h₂ := xy.2.val_lt
      omega
    · dsimp [rawSums]
      have h₁ := (a.1*xy.1^2).val_lt
      have h₂ := (b.1*xy.2^2).val_lt
      omega
  have hcard : Carries.card ≤ 4 := by
    dsimp [Carries]
    rw [card_product]
    exact Nat.mul_le_mul card_le_two card_le_two
  calc
    (crossPairs (pointsOf a) (pointsOf b) z).card ≤ S.card := hs
    _ = ∑ r ∈ Carries, (fiber S (rawSums a.1 b.1) r).card := by
      calc
        S.card = ∑ r ∈ Carries, (S.filter fun xy => rawSums a.1 b.1 xy = r).card :=
          card_eq_sum_card_fiberwise hcarry
        _ = _ := by
          apply sum_congr rfl
          intro r _
          congr 1
          ext xy
          simp
    _ ≤ ∑ _ ∈ Carries, 2 := sum_le_sum fun r _ => raw_fiber a.1 b.1 hab r S
    _ = Carries.card * 2 := by simp
    _ ≤ 8 := by omega

end BoundedRank

namespace BoundedRank

private theorem count_union {X I : Type*} [DecidableEq X] (K : Finset I) (f : I → Finset X) (c : ℕ)
    (h : ∀ i ∈ K, (f i).card ≤ c) :
    (K.biUnion f).card ≤ K.card * c := by
  classical
  calc
    _ ≤ ∑ i ∈ K, (f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ K, c := sum_le_sum h
    _ = _ := by simp

/-- Number of translated charts used when the aspect ratio is at most R. -/
def chartBound (R : ℕ) := 9 * (2*R+2)
def fiberBound (R : ℕ) := chartBound R * 2
def pairBound (R : ℕ) := chartBound R * chartBound R * 8

/-- The finite construction in product coordinates, before transport by CRT. -/
theorem product_basis (ratio D E : ℕ) [NeZero D] [NeZero E]
    (hD : 16 ≤ D) (hE : 16 ≤ E) (hDE : D ≤ ratio*E) (hED : E ≤ ratio*D) :
    ∃ Γ : Finset (ZMod D × ZMod E),
      (∀ z, 1 ≤ (sumPairs Γ z).card ∧ (sumPairs Γ z).card ≤ pairBound ratio) ∧
      (∀ z : ZMod D, (fiber Γ Prod.fst z).card ≤ fiberBound ratio) ∧
      (∀ z : ZMod E, (fiber Γ Prod.snd z).card ≤ fiberBound ratio) := by
  classical
  obtain ⟨R, hp, hR, hR2, hRmin⟩ := prime_window D E hD hE
  let _ : Fact R.Prime := ⟨hp⟩
  have hRD := hRmin.trans (min_le_left D E)
  have hRE := hRmin.trans (min_le_right D E)
  obtain ⟨C, hC, hnonzero, hcoeff, hcover⟩ := prime_field_charts hR
  let Types : Finset (Chart R) := C ×ˢ (shifts R D ×ˢ shifts R E)
  let Γ : Finset (ZMod D × ZMod E) := Types.biUnion pointsOf
  have hTypes : Types.card ≤ chartBound ratio := by
    dsimp [Types]
    rw [card_product, card_product]
    rcases le_total D E with hd | he
    · rw [min_eq_left hd] at hR2
      have hd' := shift_card hp.pos (by omega : 0 < D) (m := 2) (by omega)
      have he' := shift_card hp.pos (by omega : 0 < E) (m := 2*ratio) (by nlinarith only [hED, Nat.mul_le_mul_left ratio hR2.le])
      calc
        _ ≤ 3 * (_ * _) := Nat.mul_le_mul hC (Nat.mul_le_mul hd' he')
        _ ≤ chartBound ratio := by unfold chartBound; omega
    · rw [min_eq_right he] at hR2
      have hd' := shift_card hp.pos (by omega : 0 < D) (m := 2*ratio) (by nlinarith only [hDE, Nat.mul_le_mul_left ratio hR2.le])
      have he' := shift_card hp.pos (by omega : 0 < E) (m := 2) (by omega)
      calc
        _ ≤ 3 * (_ * _) := Nat.mul_le_mul hC (Nat.mul_le_mul hd' he')
        _ ≤ chartBound ratio := by unfold chartBound; omega
  have member_of_chart {a : Chart R} (ha : a ∈ Types) (x : ZMod R) :
      chartPoint (D := D) (E := E) a x ∈ Γ :=
    mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ (mem_univ _)⟩
  have coeff_of_chart {a : Chart R} (ha : a ∈ Types) : a.1 ∈ C := (mem_product.mp ha).1
  refine ⟨Γ, ?_, ?_, ?_⟩
  · intro z
    constructor
    · obtain ⟨a, ha, b, hb, x, y, hx, hy⟩ :=
        hcover (z.1.val : ZMod R) (z.2.val : ZMod R)
      have hxs : (↑(x.val + y.val) : ZMod R) = (z.1.val : ZMod R) := by
        simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hx
      have hys : (↑((a*x^2).val + (b*y^2).val) : ZMod R) = (z.2.val : ZMod R) := by
        simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hy
      obtain ⟨i, hi, his⟩ :=
        capture_shift hp.pos x.val_lt y.val_lt z.1.val_lt hxs
      obtain ⟨j, hj, hjs⟩ :=
        capture_shift hp.pos (a*x^2).val_lt (b*y^2).val_lt z.2.val_lt hys
      have hai : (a, i, j) ∈ Types := mem_product.mpr ⟨ha, mem_product.mpr ⟨hi, hj⟩⟩
      have hbi : (b, 0, 0) ∈ Types :=
        mem_product.mpr ⟨hb, mem_product.mpr ⟨zero_mem_shifts R D, zero_mem_shifts R E⟩⟩
      apply Finset.card_pos.mpr
      refine ⟨(chartPoint (a, i, j) x, chartPoint (b, 0, 0) y),
        mem_sumPairs.mpr ⟨member_of_chart hai _, member_of_chart hbi _, ?_⟩⟩
      apply Prod.ext
      · have hh := congrArg (fun n : ℤ => (n : ZMod D)) his
        push_cast at hh
        simp only [ZMod.natCast_zmod_val] at hh
        dsimp [chartPoint]
        push_cast
        linear_combination hh
      · have hh := congrArg (fun n : ℤ => (n : ZMod E)) hjs
        push_cast at hh
        simp only [ZMod.natCast_zmod_val] at hh
        dsimp [chartPoint]
        push_cast
        linear_combination hh
    · let T := Types ×ˢ Types
      let pieces (p : Chart R × Chart R) := crossPairs (pointsOf p.1) (pointsOf p.2) z
      have hsub : sumPairs Γ z ⊆ T.biUnion pieces := by
        intro p hp
        obtain ⟨ha, hb, hz⟩ := mem_sumPairs.mp hp
        obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
        obtain ⟨j, hj, hbj⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨(i,j), mem_product.mpr ⟨hi,hj⟩,
          mem_crossPairs.mpr ⟨hai,hbj,hz⟩⟩
      have hbound : ∀ p ∈ T, (pieces p).card ≤ 8 := by
        intro p hp
        obtain ⟨hi, hj⟩ := mem_product.mp hp
        exact chart_pair_bound hRD hRE p.1 p.2 (hcoeff _ (coeff_of_chart hi) _ (coeff_of_chart hj)) z
      calc
        (sumPairs Γ z).card ≤ (T.biUnion pieces).card := card_le_card hsub
        _ ≤ T.card * 8 := count_union T pieces 8 hbound
        _ ≤ pairBound ratio := by
          dsimp [T]
          rw [card_product]
          exact Nat.mul_le_mul_right 8 (Nat.mul_le_mul hTypes hTypes)
  · intro z
    let pieces (p : Chart R) := fiber (pointsOf (D := D) (E := E) p) Prod.fst z
    have hsub : fiber Γ Prod.fst z ⊆ Types.biUnion pieces := by
      intro x hx
      obtain ⟨ha, hz⟩ := mem_fiber.mp hx
      obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i, hi, mem_fiber.mpr ⟨hai,hz⟩⟩
    calc
      (fiber Γ Prod.fst z).card ≤ (Types.biUnion pieces).card := card_le_card hsub
      _ ≤ Types.card * 2 := count_union Types pieces 2 (fun i _ => first_fiber_of_chart hRD i z)
      _ ≤ fiberBound ratio := Nat.mul_le_mul_right 2 hTypes
  · intro z
    let pieces (p : Chart R) := fiber (pointsOf (D := D) (E := E) p) Prod.snd z
    have hsub : fiber Γ Prod.snd z ⊆ Types.biUnion pieces := by
      intro x hx
      obtain ⟨ha, hz⟩ := mem_fiber.mp hx
      obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i, hi, mem_fiber.mpr ⟨hai,hz⟩⟩
    calc
      (fiber Γ Prod.snd z).card ≤ (Types.biUnion pieces).card := card_le_card hsub
      _ ≤ Types.card * 2 := count_union Types pieces 2
        (fun i hi => second_fiber_of_chart hRE i (hnonzero _ (coeff_of_chart hi)) z)
      _ ≤ fiberBound ratio := Nat.mul_le_mul_right 2 hTypes

/-- Lemma 2 of PAPER.md with the explicit constants used by the main theorem. -/
theorem finite_auxiliary_basis (ratio D E : ℕ) (h : D.Coprime E)
    (hD : 16 ≤ D) (hE : 16 ≤ E) (hDE : D ≤ ratio*E) (hED : E ≤ ratio*D) :
    ∃ C : Finset (ZMod (D * E)), IsAuxiliaryBasis h C (pairBound ratio) (fiberBound ratio) := by
  classical
  let _ : NeZero D := ⟨by omega⟩
  let _ : NeZero E := ⟨by omega⟩
  obtain ⟨Γ, hs, h₁, h₂⟩ := product_basis ratio D E hD hE hDE hED
  let e := ZMod.chineseRemainder h
  let C := Γ.map e.symm.toEquiv.toEmbedding
  have hmem (x : ZMod (D*E)) : x ∈ C ↔ e x ∈ Γ := by
    change x ∈ Γ.map e.symm.toEquiv.toEmbedding ↔ e x ∈ Γ
    simp only [mem_map, RingEquiv.toEquiv_eq_coe, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, hy, he⟩
      rw [← he]
      simpa using hy
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro z
    let pe := e.toEquiv.prodCongr e.toEquiv
    have hc : (sumPairs C z).card = (sumPairs Γ (e z)).card := by
      apply card_equiv pe
      intro p
      simp only [mem_sumPairs, hmem, pe, Equiv.prodCongr_apply, RingEquiv.toEquiv_eq_coe]
      change e p.1 ∈ Γ ∧ e p.2 ∈ Γ ∧ p.1 + p.2 = z ↔
        e p.1 ∈ Γ ∧ e p.2 ∈ Γ ∧ e p.1 + e p.2 = e z
      rw [← map_add, e.injective.eq_iff]
    rw [hc]
    exact hs (e z)
  · intro r
    have hc : (fiber C (fun x => (e x).1) r).card = (fiber Γ Prod.fst r).card := by
      apply card_equiv e.toEquiv
      intro x
      simp [hmem]
    exact hc.le.trans (h₁ r)
  · intro r
    have hc : (fiber C (fun x => (e x).2) r).card = (fiber Γ Prod.snd r).card := by
      apply card_equiv e.toEquiv
      intro x
      simp [hmem]
    exact hc.le.trans (h₂ r)

#print axioms finite_auxiliary_basis

end BoundedRank
