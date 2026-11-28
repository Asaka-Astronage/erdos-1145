import Scale

namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

theorem grid_wide (k : ℕ) : 2*p.data.P k < p.data.G k := by
  let i := p.index k
  let s := p.clock.time i
  let δ := p.clock.step i
  let a := p.clock.time (i-p.gridAge)
  let b := p.clock.time (i-p.gridEnd)
  have hi := p.period_le_index k
  have hab : b ≤ a := p.clock.time_strict.monotone (Nat.sub_le_sub_left p.gridAge_le_end i)
  have hn := p.height_grid i
  rw [p.mass_grid] at hn
  change 2*(((2*((p.T+1)*(a-b)) : ℕ) : ℝ)) ≤ p.height (p.data.G k) at hn
  push_cast [Nat.cast_sub hab] at hn
  have gt := p.grid_times hi
  have e₁ : (p.T:ℝ)*a=s := by exact_mod_cast gt.1
  have e₂ : (p.T:ℝ)^4*b=s := by exact_mod_cast gt.2
  have ht : (1024:ℝ) ≤ p.T := by exact_mod_cast p.T_large
  have htp : 0 < (p.T:ℝ) := by positivity
  have z : (p.now k : ℝ) ≤ (s:ℝ)+δ := by
    have h := (p.index_hi k).le
    rw [p.clock.time_succ] at h
    exact_mod_cast h
  have reserve : 1000000*((p.T:ℝ)+1)^3*δ ≤ s := by exact_mod_cast p.reserve i
  have tiny (t : ℝ) (h : 1024 ≤ t) : 128*(t+1)*t ≤ t^4 := by
    have a : 0 ≤ t := by linarith
    have h' : 256 ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
    nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg t),
      mul_le_mul_of_nonneg_right (show 1 ≤ t by linarith) a, a]
  have bc := mul_le_mul_of_nonneg_right (tiny _ ht) (Nat.cast_nonneg b)
  have δsmall : (128*(p.T:ℝ)+126)*δ ≤ s := by
    have d (t : ℝ) (hh : 0 ≤ t) : 128*t+126 ≤ 1000000*(t+1)^3 := by
      nlinarith only [hh,sq_nonneg t,(by positivity : 0 ≤ t^3)]
    exact (mul_le_mul_of_nonneg_right (d _ htp.le) (Nat.cast_nonneg _)).trans reserve
  have lb : (128*(p.T:ℝ)+126)*(p.now k:ℝ) ≤ 32*p.T*p.height (p.data.G k) := by
    nlinarith only [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 32*p.T),
      congrArg (fun x : ℝ => 128*((p.T:ℝ)+1)*x) e₁,bc,e₂,δsmall,
      mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 128*p.T+126)]
  have pp : 0 < p.data.P k := Nat.mul_pos (p.d_pos _) (p.two_pos _)
  apply (p.height_lt_iff (Nat.mul_pos (by decide) pp) (p.grid_pos _)).mp
  rw [p.height_mul (by decide) pp]
  have b₂ := p.height_le_one (by decide : 0 < 2) (by have := p.H_large; omega)
  have ub := (p.bare_height k).2.2
  have hz := p.size_reserve k
  by_contra! h
  change p.height (p.data.G k) ≤ p.height 2 + p.height (p.data.P k) at h
  nlinarith only [lb,ub,hz,htp,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (32:ℝ)*p.T),
    mul_le_mul_of_nonneg_left b₂ (by positivity : 0 ≤ (32:ℝ)*p.T)]

theorem rank_scale {ε : ℝ} (hε : 0 < ε) (hT : 4/ε ≤ p.T) (k : ℕ) :
    (p.data.P k : ℝ) ≤ (p.data.X k : ℝ)^ε := by
  have hz : 0 ≤ (p.now k:ℝ) := by positivity
  have ht : (1024:ℝ) ≤ p.T := by exact_mod_cast p.T_large
  have hp := (p.bare_height k).2.2
  have hx := (p.X_height k).1
  have ub : p.height (p.data.P k) ≤ 5*(p.now k:ℝ) := by
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (32:ℝ)*p.T)).mp
    nlinarith only [hp,mul_le_mul_of_nonneg_right ht hz,hz]
  have lb : 3*(p.T:ℝ)*(p.now k:ℝ) ≤ p.height (p.data.X k) := by
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (32:ℝ)*p.T)).mp
    nlinarith only [hx,mul_le_mul_of_nonneg_right ht hz,mul_nonneg (sq_nonneg (p.T:ℝ)) hz,hz]
  have h := (div_le_iff₀ hε).mp hT
  have hp₀ : 0 < p.data.P k := Nat.mul_pos (p.d_pos _) (p.two_pos _)
  have hx₀ : 0 < p.data.X k := by rw [p.X_eq]; exact Nat.mul_pos (Nat.mul_pos (p.W_pos _) (p.two_pos _)) (p.q_pos _)
  apply (Real.logb_le_logb p.base_gt (by exact_mod_cast hp₀)
    (Real.rpow_pos_of_pos (by exact_mod_cast hx₀) ε)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast hx₀)]
  change p.height (p.data.P k) ≤ ε*p.height (p.data.X k)
  nlinarith only [ub,mul_le_mul_of_nonneg_left lb hε.le,mul_le_mul_of_nonneg_right h hz,hz]

end BoundedRank.Calendar.Parameters
