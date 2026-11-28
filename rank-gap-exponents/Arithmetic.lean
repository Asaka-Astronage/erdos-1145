import Parameters

open Finset
namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

theorem retire_le (b : Bool) : p.retire b ≤ p.gridAge := by
  cases b
  · exact le_rfl
  · exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
theorem gridAge_le_end : p.gridAge ≤ p.gridEnd :=
  Nat.mul_le_mul_right _ (by omega)
theorem gridEnd_le_period : p.gridEnd ≤ p.period :=
  Nat.mul_le_mul_right _ (by omega)
theorem retire_le_period (b : Bool) : p.retire b ≤ p.period :=
  (p.retire_le b).trans (p.gridAge_le_end.trans p.gridEnd_le_period)
theorem wait_le_N : p.waitAge ≤ p.N := by
  have ht := p.T_large
  have h := Nat.pow_le_pow_right p.T_pos (by decide : 2 ≤ 8)
  unfold N waitAge
  exact (show 1000*p.T ≤ p.T^2 by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)).trans h
theorem wait_le_retire (b : Bool) : p.waitAge ≤ p.retire b := by
  apply p.wait_le_N.trans
  have hd := p.depth_large
  cases b <;> simp only [retire,gridAge,Bool.false_eq_true,ite_false,ite_true] <;>
    apply Nat.le_mul_of_pos_left <;> omega

@[simp] theorem mem_window {i : ℕ} {x : Birth} :
    x ∈ p.window i ↔ i-p.period ≤ x.1 ∧ x.1 < i := by simp [window]
@[simp] theorem mem_aux {i : ℕ} {x : Birth} :
    x ∈ p.aux i ↔ i-p.retire x.2 ≤ x.1 ∧ x.1 < i-p.waitAge := by
  rcases x with ⟨j,b⟩
  cases b <;> simp [aux,activeFamily,family]
theorem aux_subset (i : ℕ) : p.aux i ⊆ p.window i := by
  intro x hx
  have := p.mem_aux.mp hx
  have := p.retire_le_period x.2
  exact p.mem_window.mpr ⟨by omega,by omega⟩
@[simp] theorem mem_grid {i : ℕ} {x : Birth} :
    x ∈ p.gridSet i ↔ i-p.gridEnd ≤ x.1 ∧ x.1 < i-p.gridAge := by simp [gridSet]
@[simp] theorem mem_naked {i : ℕ} {x : Birth} :
    x ∈ p.naked i ↔ x ∈ p.window i ∧ x ∉ p.aux i := by rw [naked,mem_sdiff]
theorem grid_naked {i : ℕ} {x : Birth} (hx : x ∈ p.gridSet i) : x ∈ p.naked i := by
  have h := p.mem_grid.mp hx
  have := p.gridEnd_le_period
  have := p.retire_le x.2
  rw [mem_naked,mem_window,mem_aux]
  omega
theorem window_card (i : ℕ) : (p.window i).card ≤ 2*p.period := by
  simp only [window,card_product,Nat.card_Ico,card_univ,Fintype.card_bool]
  omega
theorem aux_card (i : ℕ) : (p.aux i).card ≤ 2*p.period :=
  (card_le_card (p.aux_subset i)).trans (p.window_card i)

theorem pD_pos (x : Birth) : 0 < p.primeD x := (prime_prime _).pos
theorem pE_pos (x : Birth) : 0 < p.primeE x := (prime_prime _).pos
theorem D_pos (x : Birth) (y : ℕ) : 0 < p.D x y := pow_pos (p.pD_pos x) _
theorem E_pos (x : Birth) (y : ℕ) : 0 < p.E x y := pow_pos (p.pE_pos x) _
theorem d_pos (k : ℕ) : 0 < p.d k := prod_pos fun i _ => p.D_pos i _
theorem e_pos (k : ℕ) : 0 < p.e k := prod_pos fun i _ => p.E_pos i _
theorem q_pos (k : ℕ) : 0 < p.q k := Nat.mul_pos (by decide) (pow_pos (by have := p.H_large; omega : 0 < p.H) _)
theorem two_pos (k : ℕ) : 0 < p.twoPower k := pow_pos (by decide : 0 < 2) _
theorem R_pos : 0 < p.R := (prime_prime _).pos
theorem BX_pos : 0 < p.BX := by
  have := p.R_pos
  have : 0 < p.H := (by decide : 0 < 16).trans_le p.H_large
  unfold BX
  positivity
theorem grid_pos (v : ℕ) : 0 < p.grid v :=
  prod_pos fun i _ => (p.factor i).pos

theorem prime_coprime {i j : ℕ} (h : i ≠ j) : (prime i).Coprime (prime j) :=
  (Nat.coprime_primes (prime_prime _) (prime_prime _)).mpr (prime_strict.injective.ne h)
theorem prime_cop_two (i : ℕ) : (prime i).Coprime 2 :=
  (Nat.coprime_primes (prime_prime _) Nat.prime_two).mpr (by have := prime_large i; omega)
theorem prime_cop_three (i : ℕ) : (prime i).Coprime 3 :=
  (Nat.coprime_primes (prime_prime _) Nat.prime_three).mpr (by have := prime_large i; omega)
theorem slot_cross (x y : Birth) : p.slot x ≠ p.slot y+1 := by
  rcases x with ⟨x,b⟩
  rcases y with ⟨y,c⟩
  cases b <;> cases c <;> simp only [slot,offset,ite_true,Bool.false_eq_true,ite_false] <;> omega
theorem slot_inj {i : ℕ} : Set.InjOn p.slot (p.window i) := by
  rintro ⟨x,b⟩ hx ⟨y,c⟩ hy eq
  have h₁ := p.mem_window.mp hx
  have h₂ := p.mem_window.mp hy
  change i-p.period ≤ x ∧ x < i at h₁
  change i-p.period ≤ y ∧ y < i at h₂
  have ee : x%p.period=y%p.period ∧ b=c := by
    cases b <;> cases c <;> simp [slot,offset] at eq ⊢ <;> omega
  have hv : x ≡ y [MOD p.period] := ee.1
  have eqxy : x=y := hv.eq_of_abs_lt (by
    rw [abs_lt]
    omega)
  exact Prod.ext eqxy ee.2

theorem DE_cop (x y : Birth) (a b : ℕ) : (p.D x a).Coprime (p.E y b) :=
  ((prime_coprime (p.slot_cross x y)).pow_left _).pow_right _
theorem D_cop_small (x : Birth) (a : ℕ) : (p.D x a).Coprime 2 ∧ (p.D x a).Coprime 3 :=
  ⟨(prime_cop_two _).pow_left _,(prime_cop_three _).pow_left _⟩
theorem E_cop_small (x : Birth) (a : ℕ) : (p.E x a).Coprime 2 ∧ (p.E x a).Coprime 3 :=
  ⟨(prime_cop_two _).pow_left _,(prime_cop_three _).pow_left _⟩
theorem d_cop_small (k : ℕ) : (p.d k).Coprime 2 ∧ (p.d k).Coprime 3 :=
  ⟨Nat.coprime_prod_left_iff.mpr (fun _ _ => (p.D_cop_small ..).1),
   Nat.coprime_prod_left_iff.mpr (fun _ _ => (p.D_cop_small ..).2)⟩
theorem e_cop_small (k : ℕ) : (p.e k).Coprime 2 ∧ (p.e k).Coprime 3 :=
  ⟨Nat.coprime_prod_left_iff.mpr (fun _ _ => (p.E_cop_small ..).1),
   Nat.coprime_prod_left_iff.mpr (fun _ _ => (p.E_cop_small ..).2)⟩

theorem q_eq (k : ℕ) : p.q k = 3^(1+p.baseExp*p.now k) := by
  rw [pow_add,pow_mul]; rfl
theorem q_step (k : ℕ) : p.q (k+1) = p.q k*p.H := by
  have eq : p.now (k+1) = p.now k+1 := by unfold now Clock.absTime; omega
  simp [q,eq,pow_succ,Nat.mul_assoc]
theorem three_dvd_H : 3 ∣ p.H := by
  exact dvd_pow_self _ (by unfold baseExp; omega : p.baseExp ≠ 0)
theorem q_next (k : ℕ) : 3*p.q k ∣ p.q (k+1) := by
  rw [p.q_step,Nat.mul_comm 3]
  exact Nat.mul_dvd_mul_left _ p.three_dvd_H
theorem PQ_cop_all (j k : ℕ) : (p.data.P j).Coprime (p.data.Q k) := by
  change (p.d j*p.twoPower j).Coprime (p.e k*p.q k)
  rw [p.q_eq]
  exact ((Nat.coprime_prod_left_iff.mpr (fun i _ => Nat.Coprime.prod_right
    (fun l _ => p.DE_cop i l _ _))).mul_right ((p.d_cop_small j).2.pow_right _)).mul_left
    (((p.e_cop_small k).1.symm.pow_left _).mul_right
      (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _))

theorem full_cop {i : ℕ} {x y : Birth} (hx : x ∈ p.window i) (hy : y ∈ p.window i)
    (hne : x ≠ y) (a b : ℕ) :
    (p.D x a*p.E x a).Coprime (p.D y b*p.E y b) := by
  have h : p.slot x ≠ p.slot y := fun eq => hne (p.slot_inj hx hy eq)
  exact (((prime_coprime h).pow_left _).pow_right _ |>.mul_right (p.DE_cop ..)).mul_left
    ((p.DE_cop y x b a).symm.mul_right (((prime_coprime (Nat.succ_ne_succ_iff.mpr h)).pow_left _).pow_right _))

theorem factor_pairwise (v : ℕ) : Pairwise fun x y => (p.auxFactor v x).N.Coprime (p.auxFactor v y).N := by
  intro x y ne
  exact p.full_cop (p.aux_subset _ x.property) (p.aux_subset _ y.property)
    (fun eq => ne (Subtype.ext eq)) _ _

theorem sum_spec (v : ℕ) (z : ZMod (p.data.modulus v)) :
    0 < (sumPairs (p.data.basis v) z).card ∧ (sumPairs (p.data.basis v) z).card ≤ p.data.sumBound := by
  have h := ProductBasis.sum_spec (p.auxFactor v) (p.factor_pairwise v) z
  refine ⟨h.1,h.2.trans (Nat.pow_le_pow_right ?_ ?_)⟩
  · simp [pairBound,chartBound]
  · simpa using p.aux_card (p.absoluteIndex v)

end BoundedRank.Calendar.Parameters
