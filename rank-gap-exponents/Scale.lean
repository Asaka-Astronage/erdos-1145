import Estimates

noncomputable section
namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

private theorem bounds_at_time {t s z δ m r o a b E W : ℝ}
    (ht : 1 ≤ t) (hd : 1 ≤ δ) (hm : m ≤ δ) (hs : s ≤ z) (hz : z ≤ s+δ)
    (reserve : 1000000*(t+1)^3*δ ≤ s)
    (ho : 0 ≤ o) (ho' : o ≤ δ) (hr : 0 ≤ r) (hr' : r ≤ 1000*t*δ)
    (ha : t*a + 2*(t+1)*t*o = 3*(t+1)*s + 2*(t+1)*t*r)
    (hb : b=2*(t+1)*(s-o))
    (he : a ≤ E) (he' : E ≤ a+2*(t+1)*δ+2*m)
    (hw : 2*b ≤ W) (hw' : W ≤ 2*b+4*(t+1)*δ+4*m) :
    |t*E - 3*(t+1)*z| ≤ z/100 ∧ |t*W - 4*(t+1)*t*z| ≤ z/100 := by
  have ht0 := ht.trans' (by norm_num : (0:ℝ) ≤ 1)
  have hd0 := hd.trans' (by norm_num : (0:ℝ) ≤ 1)
  have u : 0 ≤ t+1 := by linarith
  have v : 0 ≤ 2*(t+1)*t := by positivity
  have v' : 0 ≤ 4*(t+1)*t := by positivity
  have terms₁ : 0 ≤ t*δ := by positivity
  have terms₂ : 0 ≤ t^2*δ := by positivity
  have terms₃ : 0 ≤ t^3*δ := by positivity
  have main := reserve.trans hs
  constructor <;> rw [abs_le] <;> constructor
  · nlinarith only [ha,main,terms₁,terms₂,terms₃,hd0,
      mul_le_mul_of_nonneg_left he ht0,mul_le_mul_of_nonneg_left ho' v,
      mul_nonneg v hr,mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 3*(t+1))]
  · nlinarith only [ha,main,terms₁,terms₂,terms₃,hd0,
      mul_le_mul_of_nonneg_left he' ht0,mul_nonneg v ho,mul_le_mul_of_nonneg_left hr' v,
      mul_le_mul_of_nonneg_left hm ht0,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 3*(t+1))]
  · nlinarith only [hb,main,terms₁,terms₂,terms₃,hd0,
      mul_le_mul_of_nonneg_left hw ht0,congrArg (t*·) hb,
      mul_le_mul_of_nonneg_left ho' v',mul_le_mul_of_nonneg_left hz v']
  · nlinarith only [hb,main,terms₁,terms₂,terms₃,hd0,
      mul_le_mul_of_nonneg_left hw' ht0,congrArg (t*·) hb,mul_nonneg v' ho,
      mul_le_mul_of_nonneg_left hs v',mul_le_mul_of_nonneg_left hm ht0]

theorem weight_estimates (k : ℕ) :
    |(p.T : ℝ)*p.height (p.e k) - 3*(p.T+1)*(p.now k : ℝ)| ≤ (p.now k : ℝ)/100 ∧
    |(p.T : ℝ)*p.height (p.W k) - 4*(p.T+1)*p.T*(p.now k : ℝ)| ≤ (p.now k : ℝ)/100 := by
  let i := p.index k
  let I := p.naked i
  have hi := p.period_le_index k
  have eo := p.height_coord_prod k I p.E p.height_E p.E_pos
  have wo := p.height_W k
  have ch := p.mass_change k I
  have ch' := p.mass_change k (p.window i)
  have card : I.card ≤ 2*p.period := (Finset.card_le_card (Finset.sdiff_subset : I ⊆ _)).trans (p.window_card i)
  have E₁ : (p.mass I : ℝ) ≤ p.height (p.e k) := (Nat.cast_le.mpr ch.1).trans eo.1
  have E₂ : p.height (p.e k) ≤ (p.mass I : ℝ)+2*(p.T+1)*(p.clock.step i:ℝ)+2*p.period := by
    apply eo.2.trans
    have hc : (p.actualMass k I : ℝ) ≤ (p.mass I:ℝ)+2*((p.T:ℝ)+1)*p.clock.step i := by
      exact_mod_cast (by simpa only [weight, ← Nat.mul_assoc] using ch.2 : p.actualMass k I ≤ p.mass I + 2*(p.T+1)*p.clock.step i)
    exact add_le_add hc (by exact_mod_cast card)
  have W₁ : 2*(p.mass (p.window i):ℝ) ≤ p.height (p.W k) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ch'.1) (by norm_num)).trans wo.1
  have W₂ : p.height (p.W k) ≤ 2*(p.mass (p.window i):ℝ)+4*(p.T+1)*(p.clock.step i:ℝ)+4*p.period := by
    have hc : (p.actualMass k (p.window i) : ℝ) ≤ (p.mass (p.window i):ℝ)+2*((p.T:ℝ)+1)*p.clock.step i :=
      by exact_mod_cast (by simpa only [weight, ← Nat.mul_assoc] using ch'.2 : p.actualMass k (p.window i) ≤ p.mass (p.window i) + 2*(p.T+1)*p.clock.step i)
    have hh := wo.2
    change p.height (p.W k) ≤ 2*(p.actualMass k (p.window i):ℝ)+4*p.period at hh
    linarith
  apply bounds_at_time (s := p.clock.time i) (δ := p.clock.step i) (m := p.period)
    (r := (p.clock.time i-p.clock.time (i-p.waitAge) : ℕ))
    (o := p.clock.time (i-p.period)) (a := p.mass I) (b := p.mass (p.window i))
  · exact_mod_cast p.T_pos
  · exact_mod_cast p.clock.step_pos i
  · have := p.seed_budget i
    exact_mod_cast (by omega : p.period ≤ p.clock.step i)
  · exact_mod_cast p.index_lo k
  · have h := (p.index_hi k).le
    rw [p.clock.time_succ] at h
    exact_mod_cast h
  · exact_mod_cast p.reserve i
  · positivity
  · exact_mod_cast (p.stale_time hi).trans (p.clock.step_mono (Nat.sub_le i _))
  · positivity
  · exact_mod_cast p.recent_time i
  · exact_mod_cast p.naked_mass_eq hi
  · have hh := p.mass_window hi
    have hhR := congrArg (Nat.cast (R := ℝ)) hh
    push_cast [Nat.cast_sub (p.clock.time_strict.monotone (Nat.sub_le ..))] at hhR
    simpa only [mul_assoc,i] using hhR
  · exact E₁
  · exact E₂
  · exact W₁
  · exact W₂

theorem size_reserve (k : ℕ) : 1000*(p.T : ℝ) ≤ (p.now k : ℝ) := by
  have r := (p.reserve (p.index k)).trans (p.index_lo k)
  have d := p.clock.step_pos (p.index k)
  have h : 1000*p.T ≤ 1000000*(p.T+1)^3 := by
    have t := Nat.pow_le_pow_right (Nat.succ_pos p.T) (by decide : 1 ≤ 3)
    change (p.T+1)^1 ≤ (p.T+1)^3 at t
    rw [pow_one] at t
    omega
  exact_mod_cast h.trans ((Nat.le_mul_of_pos_right _ d).trans r)

theorem height_q (k : ℕ) : (p.now k : ℝ) ≤ p.height (p.q k) ∧ p.height (p.q k) ≤ p.now k+1 := by
  have hb : 0 < p.H := by have := p.H_large; omega
  rw [q,p.height_mul (by decide) (pow_pos hb _),p.height_pow]
  have a := p.height_nonneg (by decide : 0 < 3)
  have b := p.height_le_one (by decide : 0 < 3) (show 3 ≤ p.H by have := p.H_large; omega)
  constructor <;> linarith

theorem height_two (k : ℕ) : (p.now k : ℝ)-1 ≤ p.height (p.twoPower k) ∧
    p.height (p.twoPower k) ≤ p.now k+3 := by
  have hp := p.pure_bounds k
  have a := p.height_mono (p.q_pos k) hp.1
  have b := p.height_mono (p.two_pos k) hp.2
  rw [p.height_mul p.ratio_pos (p.two_pos k)] at a
  rw [p.height_mul (Nat.mul_pos (by decide) p.ratio_pos) (p.q_pos k),p.height_mul (by decide) p.ratio_pos] at b
  have r := p.height_le_one p.ratio_pos p.ratio_le_H
  have t := p.height_le_one (by decide : 0 < 2) (show 2 ≤ p.H by have := p.H_large; omega)
  have q := p.height_q k
  constructor <;> linarith

/-- Envelopes with integral coefficients, retaining the slack of order k/T. -/
def Narrow (p : Parameters) (k n : ℕ) : Prop :=
  (128*(p.T:ℝ)+95)*(p.now k:ℝ) ≤ 32*p.T*p.height n ∧
  32*p.T*p.height n ≤ (128*(p.T:ℝ)+97)*(p.now k:ℝ)

theorem bare_height (k : ℕ) : p.Narrow k (p.data.Q k) ∧ p.Narrow k (p.data.P k) := by
  have est := abs_le.mp (p.weight_estimates k).1
  have q := p.height_q k
  have pos : 0 ≤ (p.T:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left q.1 pos
  have h₂ := mul_le_mul_of_nonneg_left q.2 pos
  have qeq : p.height (p.data.Q k) = p.height (p.e k)+p.height (p.q k) := p.height_mul (p.e_pos _) (p.q_pos _)
  have qp : 0 < p.data.Q k := Nat.mul_pos (p.e_pos _) (p.q_pos _)
  have pp : 0 < p.data.P k := Nat.mul_pos (p.d_pos _) (p.two_pos _)
  have plo := p.height_mono qp (p.balanced k).1.le
  have phi := p.height_mono pp (p.balanced k).2.le
  rw [p.height_mul (by decide) qp] at phi
  have two := p.height_le_one (by decide : 0 < 2) (show 2 ≤ p.H by have := p.H_large; omega)
  have ub : p.height (p.data.P k) ≤ 1 + p.height (p.data.Q k) := by linarith
  have r := p.size_reserve k
  have a := mul_le_mul_of_nonneg_left plo pos
  have b := mul_le_mul_of_nonneg_left ub pos
  unfold Narrow
  rw [qeq] at *
  constructor <;> constructor <;> nlinarith only [est.1,est.2,h₁,h₂,r,a,b,pos]

theorem X_height (k : ℕ) :
    (32*(p.T:ℝ)*(4*p.T+6)-1)*(p.now k:ℝ) ≤ 32*p.T*p.height (p.data.X k) ∧
    32*p.T*p.height (p.data.X k) ≤ (32*(p.T:ℝ)*(4*p.T+6)+1)*(p.now k:ℝ) := by
  have est := abs_le.mp (p.weight_estimates k).2
  have q := p.height_q k
  have t := p.height_two k
  have pos : 0 ≤ (p.T:ℝ) := by positivity
  have r := p.size_reserve k
  rw [p.X_eq,p.height_mul (Nat.mul_pos (p.W_pos k) (p.two_pos k)) (p.q_pos k),
    p.height_mul (p.W_pos k) (p.two_pos k)]
  constructor <;> nlinarith only [est.1,est.2,r,pos,mul_le_mul_of_nonneg_left q.1 pos,
    mul_le_mul_of_nonneg_left q.2 pos,mul_le_mul_of_nonneg_left t.1 pos,mul_le_mul_of_nonneg_left t.2 pos]

end BoundedRank.Calendar.Parameters
