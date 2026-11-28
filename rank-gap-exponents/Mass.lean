import Growth

open Finset
noncomputable section
namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

/-- Comparisons of stage sizes use logarithms only on positive integers. -/
def height (n : ℕ) := Real.logb (p.H : ℝ) n
theorem base_gt : (1:ℝ) < p.H := by exact_mod_cast (by have := p.H_large; omega : 1 < p.H)
theorem height_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : p.height a ≤ p.height b :=
  Real.logb_le_logb_of_le p.base_gt (by exact_mod_cast ha) (by exact_mod_cast h)
theorem height_lt_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : p.height a < p.height b ↔ a < b := by
  rw [height,height,Real.logb_lt_logb_iff p.base_gt (by exact_mod_cast ha) (by exact_mod_cast hb),Nat.cast_lt]
theorem height_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : p.height (a*b) = p.height a+p.height b := by
  rw [height,Nat.cast_mul,Real.logb_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]
  rfl
theorem height_pow (n : ℕ) : p.height (p.H^n) = n := by
  rw [height,Nat.cast_pow,Real.logb_pow, Real.logb_self_eq_one p.base_gt,mul_one]
theorem height_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ p.height n :=
  Real.logb_nonneg p.base_gt (by exact_mod_cast hn)
theorem height_le_self {n : ℕ} (hn : 0 < n) : p.height n ≤ n := by
  rw [←p.height_pow n]
  exact p.height_mono hn (Nat.lt_pow_self (by have := p.H_large; omega : 1 < p.H)).le
theorem height_le_one {n : ℕ} (hn : 0 < n) (h : n ≤ p.H) : p.height n ≤ 1 := by
  simpa using (p.height_mono hn (h.trans_eq (pow_one p.H).symm)).trans_eq (p.height_pow 1)

theorem height_prod {ι : Type*} (I : Finset ι) (f : ι → ℕ) (h : ∀ x ∈ I, 0 < f x) :
    p.height (∏ x ∈ I, f x) = ∑ x ∈ I, p.height (f x) := by
  unfold height
  rw [Nat.cast_prod,Real.logb_prod]
  exact fun i hi => by exact_mod_cast (h i hi).ne'
theorem height_rounded {r : ℕ} (hr : 1 < r) (hr' : r ≤ p.H) (y : ℕ) :
    (y : ℝ) ≤ p.height (p.rounded r y) ∧ p.height (p.rounded r y) ≤ y+1 := by
  have h := p.rounded_bounds hr y
  have hp : 0 < p.H^y := pow_pos (by have := p.H_large; omega) _
  have lo := p.height_mono hp h.1
  have hi := p.height_mono (hp.trans_le h.1) h.2
  rw [p.height_pow] at lo
  rw [p.height_mul (by omega) hp,p.height_pow] at hi
  have := p.height_le_one (by omega : 0 < r) hr'
  exact ⟨lo,by linarith⟩
theorem R_le_H : p.R ≤ p.H := by
  apply le_trans _ p.ratio_le_H
  calc
    p.R = p.R^1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right p.R_pos (by have := p.period_pos; omega : 1 ≤ 2*p.period)
theorem height_D (x : Birth) (y : ℕ) :
    (y:ℝ) ≤ p.height (p.D x y) ∧ p.height (p.D x y) ≤ y+1 :=
  p.height_rounded ((by decide : 1 < 5).trans_le (prime_large _)) ((p.primeD_le _).trans p.R_le_H) _
theorem height_E (x : Birth) (y : ℕ) :
    (y:ℝ) ≤ p.height (p.E x y) ∧ p.height (p.E x y) ≤ y+1 :=
  p.height_rounded ((by decide : 1 < 5).trans_le (prime_large _)) ((p.primeE_le _).trans p.R_le_H) _

def mass (I : Finset Birth) := ∑ x ∈ I, p.weight x.1
def actualMass (k : ℕ) (I : Finset Birth) := ∑ x ∈ I, p.atWeight k x

theorem mass_change (k : ℕ) (I : Finset Birth) :
    p.mass I ≤ p.actualMass k I ∧ p.actualMass k I ≤ p.mass I+2*p.weight (p.index k) := by
  let h := p.index k-p.period
  let J : Finset Birth := {h} ×ˢ univ
  refine ⟨sum_le_sum (fun x _ => p.weight_le_actual k x),?_⟩
  have hi (x : Birth) : p.atWeight k x ≤ p.weight x.1 + if x ∈ J then p.weight (p.index k) else 0 := by
    have mem : x ∈ J ↔ x.1=h := by simp only [J,mem_product,mem_singleton,mem_univ,and_true]
    by_cases eq : x.1=h
    · simp only [atWeight,← show h = p.index k-p.period from rfl,ite_eq_left eq,ite_eq_left (mem.mpr eq)]
      exact (p.prep_hi k).trans (Nat.le_add_left ..)
    · simp only [atWeight,← show h = p.index k-p.period from rfl,ite_eq_right eq,ite_eq_right (fun h => eq (mem.mp h)),Nat.add_zero,le_refl]
  have sum := Finset.sum_le_sum (s := I) (fun x _ => hi x)
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.sum_const,smul_eq_mul] at sum
  have card : (I ∩ J).card ≤ 2 := (card_le_card inter_subset_right).trans (by simp [J])
  exact sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ card) _)

theorem weight_Ico {a b : ℕ} (h : a ≤ b) :
    (∑ j ∈ Ico a b, p.weight j) = (p.T+1)*(p.clock.time b-p.clock.time a) := by
  unfold weight
  rw [← Finset.mul_sum]
  congr 1
  have := p.clock.mass_Ico h
  omega

theorem mass_window {i : ℕ} (hi : p.period ≤ i) :
    p.mass (p.window i) = 2*((p.T+1)*(p.clock.time i-p.clock.time (i-p.period))) := by
  simp only [mass,window,Finset.sum_product,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
  rw [← mul_sum,p.weight_Ico (by omega)]

theorem mass_grid (i : ℕ) :
    p.mass (p.gridSet i) = 2*((p.T+1)*(p.clock.time (i-p.gridAge)-p.clock.time (i-p.gridEnd))) := by
  simp only [mass,gridSet,Finset.sum_product,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
  rw [← mul_sum,p.weight_Ico (by have := p.gridAge_le_end; omega)]

theorem mass_family (s : Finset ℕ) (b : Bool) :
    p.mass (family s b) = ∑ j ∈ s, p.weight j := by simp [mass,family]

theorem mass_aux (i : ℕ) :
    p.mass (p.aux i) = (p.T+1)*(p.clock.time (i-p.waitAge)-p.clock.time (i-p.retire false)) +
      (p.T+1)*(p.clock.time (i-p.waitAge)-p.clock.time (i-p.retire true)) := by
  have hd : Disjoint (p.activeFamily i false) (p.activeFamily i true) := by
    apply disjoint_left.mpr
    simp [activeFamily,family]
  rw [mass,aux,sum_union hd]
  change p.mass (family _ false)+p.mass (family _ true) = _
  rw [p.mass_family,p.mass_family,p.weight_Ico (by have := p.wait_le_retire false; omega),
    p.weight_Ico (by have := p.wait_le_retire true; omega)]

theorem mass_add (i : ℕ) : p.mass (p.naked i)+p.mass (p.aux i) = p.mass (p.window i) :=
  sum_sdiff (p.aux_subset i)

theorem height_coord_prod (k : ℕ) (I : Finset Birth) (f : Birth → ℕ → ℕ)
    (spec : ∀ x (y : ℕ), (y : ℝ) ≤ p.height (f x y) ∧ p.height (f x y) ≤ y+1)
    (pos : ∀ x y, 0 < f x y) :
    (p.actualMass k I : ℝ) ≤ p.height (∏ x ∈ I, f x (p.atWeight k x)) ∧
    p.height (∏ x ∈ I, f x (p.atWeight k x)) ≤ p.actualMass k I + (I.card : ℝ) := by
  rw [p.height_prod _ _ (fun _ _ => pos ..)]
  simp only [actualMass,Nat.cast_sum]
  refine ⟨sum_le_sum (fun _ _ => (spec ..).1),?_⟩
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := I) (fun x _ => (spec x (p.atWeight k x)).2)

theorem height_W (k : ℕ) :
    2*(p.actualMass k (p.window (p.index k)) : ℝ) ≤ p.height (p.W k) ∧
    p.height (p.W k) ≤ 2*(p.actualMass k (p.window (p.index k)) : ℝ) + 4*p.period := by
  let I := p.window (p.index k)
  have a := p.height_coord_prod k I p.D p.height_D p.D_pos
  have b := p.height_coord_prod k I p.E p.height_E p.E_pos
  have hc : (I.card : ℝ) ≤ 2*p.period := by exact_mod_cast p.window_card (p.index k)
  have eq : p.W k = (∏ x ∈ I, p.D x (p.atWeight k x))*(∏ x ∈ I, p.E x (p.atWeight k x)) :=
    prod_mul_distrib
  rw [eq,p.height_mul (prod_pos (fun _ _ => p.D_pos ..)) (prod_pos (fun _ _ => p.E_pos ..))]
  change _ ≤ _ ∧ _ ≤ 2*(p.actualMass k I : ℝ) + 4*p.period
  constructor <;> linarith only [a.1,a.2,b.1,b.2,hc]

theorem height_grid (i : ℕ) :
    2*(p.mass (p.gridSet i) : ℝ) ≤ p.height (∏ x ∈ p.gridSet i, p.full x) := by
  rw [p.height_prod _ p.full (fun x _ => (p.factor x).pos)]
  simp only [mass,Nat.cast_sum,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [full,p.height_mul (p.D_pos ..) (p.E_pos ..)]
  linarith only [(p.height_D x (p.weight x.1)).1,(p.height_E x (p.weight x.1)).1]

end BoundedRank.Calendar.Parameters
