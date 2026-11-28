import Epochs
import Representations

noncomputable section
namespace BoundedRank.Calendar.Parameters
open Schedule
variable (p : Parameters)
theorem P_pos (k : ℕ) : 0 < p.data.P k := Nat.mul_pos (p.d_pos _) (p.two_pos _)
theorem Q_pos (k : ℕ) : 0 < p.data.Q k := Nat.mul_pos (p.e_pos _) (p.q_pos _)
theorem anchor_pos (k : ℕ) (s : Side) : 0 < p.schedule.anchorMod k s := by
  cases s; exact p.P_pos _; exact p.Q_pos _
theorem X_pos (k : ℕ) : 0 < p.data.X k := p.schedule.X_pos _
theorem anchor_height (k : ℕ) (s : Side) : p.Narrow k (p.schedule.anchorMod k s) := by
  cases s; exact (p.bare_height _).2; exact (p.bare_height _).1

theorem pure_height (k : ℕ) (s : Side) :
    (p.now k : ℝ)-1 ≤ p.height (p.schedule.pureMod k s) ∧
    p.height (p.schedule.pureMod k s) ≤ p.now k+3 := by
  cases s
  · exact p.height_two k
  · have h := p.height_q k
    change _ ≤ p.height (p.q k) ∧ p.height (p.q k) ≤ _
    constructor <;> linarith

theorem diameter_reserve (v : ℕ) :
    (128*(p.T:ℝ)+95)*(p.clock.step (p.absoluteIndex v):ℝ) ≤ p.clock.time (p.absoluteIndex v) := by
  have h : (1000000:ℝ)*(p.T+1)^3*(p.clock.step (p.absoluteIndex v):ℝ) ≤ p.clock.time (p.absoluteIndex v) :=
    by exact_mod_cast p.reserve (p.absoluteIndex v)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have t : 0 ≤ (p.T:ℝ) := by positivity
  nlinarith only [t,sq_nonneg (p.T:ℝ),(by positivity : (0:ℝ) ≤ (p.T:ℝ)^3)]

/-- A bound for the largest possible old endpoint including the factor
used to clear both anchor denominators. -/
theorem upper_endpoint (k : ℕ) :
    32*(p.T:ℝ)*p.height ((12*(p.data.L+5))*p.data.X k) ≤
    (32*(p.T:ℝ)*(4*p.T+6)+2)*(p.now k:ℝ) := by
  have hd := p.seed_budget (p.index k)
  have h : p.height (12*(p.data.L+5)) ≤ p.clock.step (p.index k) :=
    (p.height_le_self (by omega)).trans (by exact_mod_cast (by omega : 12*(p.data.L+5) ≤ p.clock.step (p.index k)))
  have r := (p.reserve (p.index k)).trans (p.index_lo k)
  have r' : 32*(p.T:ℝ)*(p.clock.step (p.index k):ℝ) ≤ p.now k := by
    have hr : (32*p.T)*p.clock.step (p.index k) ≤ p.now k := by
      apply le_trans _ r
      apply Nat.mul_le_mul_right
      have := Nat.pow_le_pow_right (by omega : 0 < p.T+1) (by decide : 1 ≤ 3)
      rw [pow_one] at this
      omega
    exact_mod_cast hr
  rw [p.height_mul (by omega) (p.X_pos _)]
  nlinarith only [(p.X_height k).2,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (32:ℝ)*p.T),r']

def reach := (p.depth+2)*p.N
theorem time_tiny {j k : ℕ} (h : p.index j+p.reach < p.index k) :
    4*p.T*p.now j < p.now k := by
  have hh := p.clock.time_shift (p.index j+1) (p.depth+2)
  change p.clock.time (p.index j+1+p.reach)=2^(p.depth+2)*p.clock.time (p.index j+1) at hh
  rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm (2^p.depth) 4] at hh
  have lt := Nat.mul_lt_mul_of_pos_left (p.index_hi j) (by have := p.T_pos; omega : 0 < 4*p.T)
  exact lt.trans_le ((hh.symm.le.trans (p.clock.time_strict.monotone (by omega))).trans (p.index_lo k))

theorem time_far {w k : ℕ} (h : p.absoluteIndex w+p.gridAge < p.index k) :
    p.T*p.now (p.endStage w) < p.now k := by
  have hh := p.clock.time_shift (p.absoluteIndex w+1) p.depth
  change p.clock.time (p.absoluteIndex w+1+p.gridAge) = p.T*p.clock.time (p.absoluteIndex w+1) at hh
  have lt := Nat.mul_lt_mul_of_pos_left (show p.now (p.endStage w)<p.clock.time (p.absoluteIndex w+1) by
    have := p.last_time w; omega) p.T_pos
  exact lt.trans_le ((hh.symm.le.trans (p.clock.time_strict.monotone (by omega))).trans (p.index_lo k))

theorem tiny_separation {j k : ℕ} (h : p.index j+p.reach < p.index k) (s : Side) :
    (p.data.L+5)*p.data.X j < p.schedule.anchorMod k s := by
  have cd : 4*(p.T:ℝ)*p.now j < p.now k := by exact_mod_cast p.time_tiny h
  have lo := (p.anchor_height k s).1
  have hi := p.upper_endpoint j
  have hT : (1024:ℝ) ≤ p.T := by exact_mod_cast p.T_large
  have hj : (0:ℝ) < p.now j := by exact_mod_cast p.now_pos j
  suffices hl : 12*(p.data.L+5)*p.data.X j < p.schedule.anchorMod k s by
    exact (Nat.mul_le_mul_right _ (show p.data.L+5 ≤ 12*(p.data.L+5) by omega)).trans_lt hl
  apply (p.height_lt_iff (Nat.mul_pos (by omega) (p.X_pos _)) (p.anchor_pos ..)).mp
  apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < (32:ℝ)*p.T)).mp
  apply hi.trans_lt (lt_of_lt_of_le _ lo)
  have h₁ := mul_lt_mul_of_pos_left cd (by positivity : 0 < 128*(p.T:ℝ)+95)
  nlinarith only [h₁,mul_le_mul_of_nonneg_right hT hj.le,hj,
    mul_nonneg (sq_nonneg (p.T:ℝ)) hj.le]

theorem far_separation {w k : ℕ} (h : p.absoluteIndex w+p.gridAge < p.index k) (s : Side) :
    12*(p.data.L+5)*p.data.X (p.endStage w) <
      p.schedule.anchorMod k s * p.schedule.anchorMod (p.firstStage w) s.other := by
  let d := p.endStage w
  let l := p.firstStage w
  have cd : (p.T:ℝ)*p.now d < p.now k := by exact_mod_cast p.time_far h
  have lo := (p.anchor_height k s).1
  have lo' := (p.anchor_height l s.other).1
  have hi := p.upper_endpoint d
  have a := p.first_time w
  have b := p.last_time w
  rw [p.clock.time_succ,← a] at b
  have diam : (p.now d:ℝ) ≤ p.now l+(p.clock.step (p.absoluteIndex w):ℝ) := by
    exact_mod_cast (by omega : p.now (p.endStage w) ≤ p.now (p.firstStage w)+p.clock.step (p.absoluteIndex w))
  have r := p.diameter_reserve w
  rw [← a] at r
  have ld : (p.now l:ℝ) ≤ p.now d := by
    have hp := p.clock.step_pos (p.absoluteIndex w)
    exact_mod_cast (by omega : p.now (p.firstStage w) ≤ p.now (p.endStage w))
  have hT : 0 < (p.T:ℝ) := by exact_mod_cast p.T_pos
  have hd : (0:ℝ) < p.now d := by exact_mod_cast p.now_pos _
  apply (p.height_lt_iff (Nat.mul_pos (by omega) (p.X_pos _)) (Nat.mul_pos (p.anchor_pos ..) (p.anchor_pos ..))).mp
  rw [p.height_mul (p.anchor_pos ..) (p.anchor_pos ..)]
  apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < (32:ℝ)*p.T)).mp
  nlinarith only [hi,lo,lo', mul_lt_mul_of_pos_left cd (by positivity : 0 < 128*(p.T:ℝ)+95),
    mul_le_mul_of_nonneg_left diam (by positivity : 0 ≤ 128*(p.T:ℝ)+95),r,ld,hd,mul_pos hT hd]

end BoundedRank.Calendar.Parameters
