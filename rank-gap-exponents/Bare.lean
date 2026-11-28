import Arithmetic

open Finset
namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

theorem period_le_index (k : ℕ) : p.period ≤ p.index k := Nat.le_add_right ..
theorem index_lo (k : ℕ) : p.clock.time (p.index k) ≤ p.now k := p.clock.lower .. 
theorem index_hi (k : ℕ) : p.now k < p.clock.time (p.index k+1) := p.clock.upper ..
theorem index_mono : Monotone p.index := fun _ _ h => Nat.add_le_add_left (p.clock.block_mono _ h) _
theorem now_next (k : ℕ) : p.now (k+1) = p.now k+1 := by unfold now Clock.absTime; omega
theorem same_index {j k : ℕ} (hb : p.blk j=p.blk k) : p.index j=p.index k :=
  congrArg (p.period+·) hb
theorem prep_lo (k : ℕ) : p.weight (p.index k-p.period) ≤ p.growing k := by
  apply Nat.mul_le_mul_left
  exact le_min (p.clock.step_mono (Nat.sub_le ..)) (Nat.le_add_right ..)
theorem prep_hi (k : ℕ) : p.growing k ≤ p.weight (p.index k) :=
  Nat.mul_le_mul_left _ (min_le_left ..)
theorem weight_le_actual (k : ℕ) (i : Birth) : p.weight i.1 ≤ p.atWeight k i := by
  unfold atWeight
  split
  next h => simpa [h] using p.prep_lo k
  next => rfl
theorem weight_dvd {x y r : ℕ} (h : x ≤ y) : p.rounded r x ∣ p.rounded r y :=
  pow_dvd_pow _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by have := p.H_large; omega) h))
theorem actual_le_actual {j k : ℕ} (hj : j ≤ k) (hb : p.index j=p.index k) (i : Birth) :
    p.atWeight j i ≤ p.atWeight k i := by
  have h : p.now j ≤ p.now k := Nat.add_le_add_left hj _
  unfold atWeight
  rw [hb]
  split
  · unfold growing
    rw [hb]
    exact Nat.mul_le_mul_left _ (min_le_min_left _ (by omega))
  · rfl
theorem naked_divides {j k : ℕ} (hj : j ≤ k) (hb : p.index j=p.index k) :
    p.d j ∣ p.d k ∧ p.e j ∣ p.e k := by
  unfold d e
  rw [hb]
  exact ⟨prod_dvd_prod_of_dvd _ _ (fun i _ => p.weight_dvd (p.actual_le_actual hj hb i)),
    prod_dvd_prod_of_dvd _ _ (fun i _ => p.weight_dvd (p.actual_le_actual hj hb i))⟩
theorem naked_factor {k : ℕ} {i : Birth} (h : i ∈ p.naked (p.index k)) :
    (p.factor i).D ∣ p.d k ∧ (p.factor i).E ∣ p.e k :=
  ⟨(p.weight_dvd (p.weight_le_actual k i)).trans (dvd_prod_of_mem _ h),
   (p.weight_dvd (p.weight_le_actual k i)).trans (dvd_prod_of_mem _ h)⟩

theorem modulus_eq (v : ℕ) : p.data.modulus v = ∏ x ∈ p.aux (p.absoluteIndex v), p.full x := by
  change (∏ x : p.aux (p.absoluteIndex v), p.full x.val) = _
  rw [Finset.prod_coe_sort]
theorem aux_coprime (k : ℕ) : (p.data.u k).Coprime (p.data.M k) := by
  rw [StageData.M,p.modulus_eq]
  apply Nat.Coprime.prod_right
  intro x hx
  change x ∈ p.aux (p.index k) at hx
  have h (y : Birth) (hy : y ∈ p.naked (p.index k)) :=
    p.full_cop (p.mem_naked.mp hy).1 (p.aux_subset _ hx)
      (fun eq => (p.mem_naked.mp hy).2 (eq ▸ hx)) (p.atWeight k y) (p.weight x.1)
  have hd : (p.d k).Coprime (p.full x) := Nat.coprime_prod_left_iff.mpr
    (fun y hy => (Nat.coprime_mul_iff_left.mp (h y hy)).1)
  have he : (p.e k).Coprime (p.full x) := Nat.coprime_prod_left_iff.mpr
    (fun y hy => (Nat.coprime_mul_iff_left.mp (h y hy)).2)
  have h₂ : (p.full x).Coprime 2 := (p.D_cop_small x _).1.mul_left (p.E_cop_small x _).1
  have h₃ : (p.full x).Coprime 3 := (p.D_cop_small x _).2.mul_left (p.E_cop_small x _).2
  change ((p.d k*p.twoPower k)*(p.e k*p.q k)).Coprime (p.full x)
  rw [p.q_eq]
  exact (hd.mul_left (h₂.symm.pow_left _)).mul_left (he.mul_left (h₃.symm.pow_left _))

theorem grid_dvd (k : ℕ) : p.data.G k ∣ p.data.u k := by
  let I := p.gridSet (p.index k)
  have sub : I ⊆ p.naked (p.index k) := fun _ h => p.grid_naked h
  have hd : (∏ i ∈ I, p.D i (p.weight i.1)) ∣ p.d k :=
    (prod_dvd_prod_of_dvd _ _ (fun i _ => p.weight_dvd (p.weight_le_actual k i))).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have he : (∏ i ∈ I, p.E i (p.weight i.1)) ∣ p.e k :=
    (prod_dvd_prod_of_dvd _ _ (fun i _ => p.weight_dvd (p.weight_le_actual k i))).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  change (∏ i ∈ I, p.D i (p.weight i.1)*p.E i (p.weight i.1)) ∣ (p.d k*p.twoPower k)*(p.e k*p.q k)
  rw [prod_mul_distrib]
  exact Nat.mul_dvd_mul (hd.trans (dvd_mul_right ..)) (he.trans (dvd_mul_right ..))

noncomputable def ratio := p.R^(2*p.period)
theorem ratio_pos : 0 < p.ratio := pow_pos p.R_pos _
theorem H_ratio : 16*p.ratio^2 ≤ p.H := by
  have h : p.ratio^2 ≤ p.R^(4*p.period+4) := by
    unfold ratio
    rw [← pow_mul]
    exact Nat.pow_le_pow_right p.R_pos (by omega)
  have hg : p.R^(4*p.period+4) ≤ 3^(16+p.R^(4*p.period+4)) :=
    (Nat.le_add_left ..).trans (Nat.lt_pow_self (by decide : 1 < 3)).le
  calc
    16*p.ratio^2 ≤ 3^4 * 3^(16+p.R^(4*p.period+4)) :=
      Nat.mul_le_mul (by decide) (h.trans hg)
    _ = p.H := by rw [← pow_add]; unfold H baseExp; congr 1; omega

theorem ratio_le_H : p.ratio ≤ p.H := by
  have := p.ratio_pos
  have h := p.H_ratio
  nlinarith only [h, Nat.le_mul_of_pos_right p.ratio this]
theorem bare_ratio (k : ℕ) : p.d k ≤ p.ratio*p.e k ∧ p.e k ≤ p.ratio*p.d k := by
  let I := p.naked (p.index k)
  have card : I.card ≤ 2*p.period := (card_le_card (sdiff_subset : I ⊆ _)).trans (p.window_card _)
  have bd {x : Birth} {y : ℕ} : p.D x y ≤ p.R * p.E x y ∧ p.E x y ≤ p.R * p.D x y := by
    have a := p.rounded_bounds (show 1 < p.primeD x from (by decide : 1 < 5).trans_le (prime_large _)) y
    have b := p.rounded_bounds (show 1 < p.primeE x from (by decide : 1 < 5).trans_le (prime_large _)) y
    exact ⟨a.2.trans (Nat.mul_le_mul (p.primeD_le _) b.1),b.2.trans (Nat.mul_le_mul (p.primeE_le _) a.1)⟩
  have aux (f g : Birth → ℕ) (h : ∀ x ∈ I, f x ≤ p.R*g x) :
      (∏ x ∈ I, f x) ≤ p.ratio*(∏ x ∈ I, g x) := by
    calc
      _ ≤ _ := Finset.prod_le_prod h
      _ = p.R^I.card * (∏ x ∈ I, g x) := by rw [prod_mul_distrib,prod_const]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.R_pos card)
  exact ⟨aux _ _ (fun _ _ => bd.1),aux _ _ (fun _ _ => bd.2)⟩

theorem now_pos (k : ℕ) : 0 < p.now k := by
  apply lt_of_lt_of_le _ (p.index_lo k)
  exact Nat.mul_pos (p.clock.step_pos _) (by have := p.N_pos; change 0 < p.N+_; omega)
theorem H_le_q (k : ℕ) : p.H ≤ p.q k := by
  have h : p.H^1 ≤ p.H^(p.now k) := Nat.pow_le_pow_right (by have := p.H_large; omega) (p.now_pos k)
  rw [pow_one] at h
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

theorem balanced (k : ℕ) : p.data.Q k < p.data.P k ∧ p.data.P k < 2*p.data.Q k := by
  let Q := p.e k*p.q k
  let d := p.d k
  let n := Nat.clog 2 (Q/d+1)
  have hd : 0 < d := p.d_pos k
  have lo : Q < d*2^n := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (Q/d+1)
    rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul hd]
    exact h
  refine ⟨lo,?_⟩
  have hdq : d ≤ Q := by
    exact (p.bare_ratio k).1.trans ((Nat.mul_comm ..).trans_le
      (Nat.mul_le_mul_left _ (p.ratio_le_H.trans (p.H_le_q k))))
  have hn : n ≠ 0 := by
    intro h
    rw [h,pow_zero,Nat.mul_one] at lo
    omega
  obtain ⟨a,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have he : 2^a ≤ Q/d := by
    have h := Nat.pow_lt_of_lt_clog (b := 2) (x := Q/d+1) (y := a) (show a < n by omega)
    omega
  have ub := (Nat.le_div_iff_mul_le hd).mp he
  have neq : d*2^a ≠ Q := by
    intro ee
    have hu : 3 ∣ Q := dvd_mul_of_dvd_right (show 3 ∣ p.q k from dvd_mul_right ..) _
    rw [← ee] at hu
    have cp := (p.d_cop_small k).2.mul_left ((by decide : Nat.Coprime 2 3).pow_left a)
    exact (by decide : ¬ 3 ∣ 1) ((Nat.dvd_gcd hu dvd_rfl).trans (cp ▸ dvd_rfl))
  change d*2^n < 2*Q
  rw [eq,pow_succ]
  have hlt : d*2^a < Q := lt_of_le_of_ne ((Nat.mul_comm ..).trans_le ub) neq
  nlinarith only [hlt]

theorem pure_bounds (k : ℕ) : p.q k ≤ p.ratio*p.twoPower k ∧
    p.twoPower k ≤ 2*p.ratio*p.q k := by
  have hp := p.balanced k
  change p.e k*p.q k < p.d k*p.twoPower k ∧ p.d k*p.twoPower k < 2*(p.e k*p.q k) at hp
  have h := p.bare_ratio k
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := p.e k) _ (p.e_pos k)
    have q := hp.1.le.trans (Nat.mul_le_mul_right _ h.1)
    nlinarith only [q]
  · apply Nat.le_of_mul_le_mul_left (c := p.d k) _ (p.d_pos k)
    have q := hp.2.le.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h.2))
    nlinarith only [q]

theorem two_next (k : ℕ) : 8*p.twoPower k ∣ p.twoPower (k+1) := by
  have hl : 8*p.twoPower k ≤ p.twoPower (k+1) := by
    apply Nat.le_of_mul_le_mul_left (c := p.ratio) _ p.ratio_pos
    have h := (p.pure_bounds k).2
    have h' := (p.pure_bounds (k+1)).1
    rw [p.q_step] at h'
    calc
      _ ≤ p.ratio*(8*(2*p.ratio*p.q k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = p.q k*(16*p.ratio^2) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ p.H_ratio).trans h'
  unfold twoPower at *
  rw [show 8=2^3 by decide,←pow_add] at *
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl)

theorem two_upper (k : ℕ) : p.twoPower (k+1) ≤ (2*p.ratio^2*p.H)*p.twoPower k := by
  have h := (p.pure_bounds (k+1)).2
  rw [p.q_step] at h
  have h' := Nat.mul_le_mul_left (2*p.ratio) (Nat.mul_le_mul_right p.H (p.pure_bounds k).1)
  nlinarith only [h,h']

end BoundedRank.Calendar.Parameters
