import Bare

open Finset
noncomputable section
namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)
def live (k : ℕ) (x : Birth) := p.D x (p.atWeight k x)*p.E x (p.atWeight k x)
def W (k : ℕ) := ∏ x ∈ p.window (p.index k), p.live k x
def packet (j y : ℕ) := ∏ b : Bool, p.D (j,b) y * p.E (j,b) y

theorem strict_retire (b : Bool) : p.retire b < p.period := by
  apply (p.retire_le b).trans_lt
  exact Nat.mul_lt_mul_of_pos_right (by have := p.depth_large; omega : p.depth < 20*p.depth+10) p.N_pos
theorem aux_fixed {k : ℕ} {x : Birth} (hx : x ∈ p.aux (p.index k)) : p.atWeight k x = p.weight x.1 := by
  have h := p.mem_aux.mp hx
  have := p.strict_retire x.2
  have := p.period_le_index k
  simp [atWeight,show x.1 ≠ p.index k-p.period by omega]
theorem W_eq (k : ℕ) : p.W k = p.data.M k*p.d k*p.e k := by
  let I := p.aux (p.index k)
  have h : (∏ x ∈ I, p.live k x) = p.data.M k := by
    rw [StageData.M,p.modulus_eq]
    exact prod_congr rfl fun x hx => by rw [live,p.aux_fixed hx]; rfl
  have h' : (∏ x ∈ p.naked (p.index k), p.live k x) = p.d k*p.e k :=
    prod_mul_distrib
  unfold W
  rw [← prod_sdiff (s₁ := I) (f := p.live k) (p.aux_subset _)]
  change (∏ x ∈ p.naked (p.index k), p.live k x) * (∏ x ∈ I, p.live k x) = _
  rw [h,h']
  ring
theorem X_eq (k : ℕ) : p.data.X k = p.W k*p.twoPower k*p.q k := by
  rw [p.W_eq]
  change p.data.M k * ((p.d k*p.twoPower k)*(p.e k*p.q k)) = _
  ring
theorem W_pos (k : ℕ) : 0 < p.W k := prod_pos fun x _ =>
  Nat.mul_pos (p.D_pos x _) (p.E_pos x _)

theorem W_split (k : ℕ) : p.W k = p.packet (p.index k-p.period) (p.growing k) *
    ∏ j ∈ Ico (p.index k-p.period+1) (p.index k), p.packet j (p.weight j) := by
  have hp := p.period_pos
  have hi := p.period_le_index k
  unfold W window
  rw [prod_product, prod_eq_prod_Ico_succ_bot (by omega : p.index k-p.period < p.index k)]
  congr 1
  · simp [packet,live,atWeight]
  · apply prod_congr rfl
    intro j hj
    have hh : j ≠ p.index k-p.period := by have := mem_Ico.mp hj; omega
    simp [packet,live,atWeight,hh]

theorem packet_mono (j : ℕ) : Monotone (p.packet j) := by
  intro a b h
  exact prod_le_prod fun c _ => Nat.mul_le_mul
    (Nat.le_of_dvd (p.D_pos ..) (p.weight_dvd h))
    (Nat.le_of_dvd (p.E_pos ..) (p.weight_dvd h))

theorem packet_bounds (j y : ℕ) :
    p.H^(4*y) ≤ p.packet j y ∧ p.packet j y ≤ p.R^4 * p.H^(4*y) := by
  have hD (b : Bool) := p.rounded_bounds (r := p.primeD (j,b))
    ((by decide : 1 < 5).trans_le (prime_large _)) y
  have hE (b : Bool) := p.rounded_bounds (r := p.primeE (j,b))
    ((by decide : 1 < 5).trans_le (prime_large _)) y
  have lower (b : Bool) : p.H^y*p.H^y ≤ p.D (j,b) y*p.E (j,b) y :=
    Nat.mul_le_mul (hD b).1 (hE b).1
  have upper (b : Bool) : p.D (j,b) y*p.E (j,b) y ≤ (p.R*p.H^y)*(p.R*p.H^y) :=
    Nat.mul_le_mul ((hD b).2.trans (Nat.mul_le_mul_right _ (p.primeD_le _)))
      ((hE b).2.trans (Nat.mul_le_mul_right _ (p.primeE_le _)))
  rw [mul_comm 4 y,pow_mul]
  unfold packet
  rw [Fintype.prod_bool]
  exact ⟨(by nlinarith only [Nat.mul_le_mul (lower true) (lower false)]),
    (by nlinarith only [Nat.mul_le_mul (upper true) (upper false)])⟩

theorem prep_step {k : ℕ} (he : p.index (k+1)=p.index k) :
    p.growing k ≤ p.growing (k+1) ∧ p.growing (k+1) ≤ p.growing k+(p.T+1) := by
  simp only [growing,he,p.now_next]
  constructor
  · apply Nat.mul_le_mul_left; omega
  · rw [← Nat.mul_add_one]
    apply Nat.mul_le_mul_left
    omega

theorem index_boundary {k : ℕ} (hb : p.index (k+1) ≠ p.index k) :
    p.index (k+1)=p.index k+1 ∧ p.now (k+1)=p.clock.time (p.index k+1) := by
  have h := p.clock.block_step p.period k
  have h' : p.index k ≤ p.index (k+1) := p.index_mono (Nat.le_succ k)
  have hs : p.index (k+1) ≤ p.index k+1 := Nat.add_le_add_left h _
  have he : p.index (k+1)=p.index k+1 := by omega
  refine ⟨he,?_⟩
  have h := p.index_lo (k+1)
  rw [he] at h
  have := p.index_hi k
  rw [p.now_next] at *
  omega
theorem W_boundary {k : ℕ} (hb : p.index (k+1) ≠ p.index k) : p.W (k+1) = p.W k := by
  obtain ⟨hi,ht⟩ := p.index_boundary hb
  have eq₁ : p.growing (k+1) = p.weight (p.index (k+1)-p.period) := by
    unfold growing weight
    rw [← hi] at ht
    simp only [ht,Nat.sub_self,Nat.add_zero]
    rw [min_eq_right (p.clock.step_mono (Nat.sub_le ..))]
  have eq₂ : p.growing k = p.weight (p.index k) := by
    unfold growing weight
    rw [min_eq_left]
    have h := ht
    rw [p.clock.time_succ,p.now_next] at h
    have := p.clock.step_pos (p.index k-p.period)
    omega
  have hp := p.period_le_index k
  have hm : 2 ≤ p.period := (Nat.le_mul_of_pos_right _ p.N_pos : 20*p.depth+10 ≤ p.period) |>.trans' (by omega)
  have hidx : p.index k+1-p.period = p.index k-p.period+1 := by omega
  have same (b : Bool) : p.slot (p.index k-p.period,b) = p.slot (p.index k,b) := by
    unfold slot
    simp only
    have ee := Nat.add_mod_right (p.index k-p.period) p.period
    rw [Nat.sub_add_cancel hp] at ee
    rw [ee]
  have eq (y : ℕ) : p.packet (p.index k-p.period) y = p.packet (p.index k) y := by
    apply prod_congr rfl
    intro b _
    simp only [D,E,primeD,primeE,same]
  rw [p.W_split (k+1),p.W_split k,eq₁,eq₂,eq,hi,hidx]
  rw [prod_Ico_succ_top (by omega : p.index k-p.period+1+1 ≤ p.index k)]
  rw [prod_eq_prod_Ico_succ_bot (by omega : p.index k-p.period+1 < p.index k)]
  ring

def growthFactor := p.R^4*p.H^(4*(p.T+1))
theorem W_step (k : ℕ) : p.W k ≤ p.W (k+1) ∧ p.W (k+1) ≤ p.growthFactor*p.W k := by
  by_cases he : p.index (k+1) = p.index k
  · obtain ⟨h,h'⟩ := p.prep_step he
    have ub := (p.packet_bounds (p.index k-p.period) (p.growing (k+1))).2
    have low := (p.packet_bounds (p.index k-p.period) (p.growing k)).1
    have ex : 4*p.growing (k+1) ≤ 4*p.growing k+4*(p.T+1) := by omega
    have ub' := ub.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := p.H_large; omega) ex))
    rw [pow_add] at ub'
    have lim : p.packet (p.index k-p.period) (p.growing (k+1)) ≤
        p.growthFactor*p.packet (p.index k-p.period) (p.growing k) := by
      unfold growthFactor
      nlinarith only [ub',Nat.mul_le_mul_left (p.R^4*p.H^(4*(p.T+1))) low]
    rw [p.W_split k,p.W_split (k+1),he]
    exact ⟨Nat.mul_le_mul_right _ (p.packet_mono _ h),by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ lim⟩
  · rw [p.W_boundary he]
    have hR := p.R_pos
    have hH := p.H_large
    exact ⟨le_rfl,Nat.le_mul_of_pos_left _ (by unfold growthFactor; positivity)⟩

theorem X_growth (k : ℕ) : 2*p.data.X k ≤ p.data.X (k+1) := by
  rw [p.X_eq,p.X_eq]
  have h := Nat.le_of_dvd (p.two_pos _) (p.two_next k)
  have h₂ : 2*p.twoPower k ≤ p.twoPower (k+1) := by omega
  have hq := Nat.le_of_dvd (p.q_pos _) ((dvd_mul_left _ _).trans (p.q_next k))
  calc
    _ = (p.W k*(2*p.twoPower k))*p.q k := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (p.W_step k).1 h₂) hq

theorem X_step (k : ℕ) : p.data.X (k+1) ≤ p.BX*p.data.X k := by
  rw [p.X_eq,p.X_eq,p.q_step]
  calc
    _ ≤ (p.growthFactor*p.W k)*((2*p.ratio^2*p.H)*p.twoPower k)*(p.q k*p.H) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (p.W_step k).2 (p.two_upper k))
    _ = (2 * p.R^(4*p.period+4) * p.H^(4*(p.T+1)+2)) * (p.W k*p.twoPower k*p.q k) := by
      unfold growthFactor ratio
      rw [pow_add p.R,pow_add p.H,← pow_mul]
      rw [show 2*p.period*2 = 4*p.period by omega]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 2 ≤ 100)
      (Nat.pow_le_pow_right p.R_pos (by omega))))

private theorem refinement {a a' b M : ℕ} (hd : 8*a ∣ a')
    (hm : a'.Coprime M) (hb : a'.Coprime b) (ha' : 0 < a') :
    ∃ t ≥ 8, a'=a*t ∧ t.Coprime (M*b) := by
  obtain ⟨u,hu⟩ := hd
  have he : a' = a*(8*u) := by rw [hu]; ring
  have hp : 0 < u := by by_contra! h; simp [show u=0 by omega] at hu; omega
  exact ⟨8*u,by omega,he,Nat.Coprime.of_dvd_left (he ▸ dvd_mul_left ..) (hm.mul_right hb)⟩

theorem refineQ (k : ℕ) (h : p.blk (k+1) = p.blk k) :
    ∃ t ≥ 8, p.data.Q (k+1) = p.data.Q k*t ∧ t.Coprime (p.data.M k*p.data.P k) := by
  have eh := (p.naked_divides (Nat.le_succ k) (p.same_index h.symm)).2
  have hd : p.data.Q k ∣ p.data.Q (k+1) := Nat.mul_dvd_mul eh ((dvd_mul_left ..).trans (p.q_next k))
  obtain ⟨t,ht⟩ := hd
  have pos (i : ℕ) : 0 < p.data.Q i := Nat.mul_pos (p.e_pos _) (p.q_pos _)
  have step : 8*p.data.Q k ≤ p.data.Q (k+1) := by
    change 8*(p.e k*p.q k) ≤ p.e (k+1)*p.q (k+1)
    rw [p.q_step,show 8*(p.e k*p.q k) = p.e k*(p.q k*8) by ring]
    exact Nat.mul_le_mul (Nat.le_of_dvd (p.e_pos _) eh) (Nat.mul_le_mul_left _ (by have := p.H_large; omega))
  have hm : (p.data.Q (k+1)).Coprime (p.data.M k) := by
    change (p.data.Q (k+1)).Coprime (p.data.modulus (p.blk k))
    rw [← h]
    exact Nat.Coprime.of_dvd_left (dvd_mul_left ..) (p.aux_coprime (k+1))
  rw [ht,Nat.mul_comm 8] at step
  exact ⟨t,Nat.le_of_mul_le_mul_left step (pos k),ht,
    Nat.Coprime.of_dvd_left (ht ▸ dvd_mul_left ..) (hm.mul_right (p.PQ_cop_all k (k+1)).symm)⟩

theorem refineP (k : ℕ) (h : p.blk (k+1) = p.blk k) :
    ∃ t ≥ 8, p.data.P (k+1) = p.data.P k*t ∧ t.Coprime (p.data.M k*p.data.Q k) := by
  have eh := (p.naked_divides (Nat.le_succ k) (p.same_index h.symm)).1
  apply refinement _ _ (p.PQ_cop_all ..)
    (Nat.mul_pos (p.d_pos _) (p.two_pos _))
  · change 8*(p.d k*p.twoPower k) ∣ p.d (k+1)*p.twoPower (k+1)
    rw [show 8*(p.d k*p.twoPower k) = p.d k*(8*p.twoPower k) by ring]
    exact Nat.mul_dvd_mul eh (p.two_next k)
  · change (p.data.P (k+1)).Coprime (p.data.modulus (p.blk k))
    rw [← h]
    exact Nat.Coprime.of_dvd_left (dvd_mul_right ..) (p.aux_coprime (k+1))

end BoundedRank.Calendar.Parameters
