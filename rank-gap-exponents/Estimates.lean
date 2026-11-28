import Mass

open Finset
namespace BoundedRank.Calendar.Parameters
variable (p : Parameters)

theorem reverse_time {i a : ℕ} (h : a*p.N ≤ i) :
    2^a*p.clock.time (i-a*p.N) = p.clock.time i := by
  rw [←p.clock.time_shift,show i-a*p.N+a*p.clock.N = i by change i-a*p.N+a*p.N=i; omega]
theorem retired_times {i : ℕ} (hi : p.period ≤ i) :
    p.T*p.clock.time (i-p.retire false) = p.clock.time i ∧
    p.T*p.clock.time (i-p.retire true) = 2*p.clock.time i := by
  refine ⟨p.reverse_time ((p.retire_le_period false).trans hi),?_⟩
  have h := p.reverse_time ((p.retire_le_period true).trans hi)
  have q : p.depth=p.depth-1+1 := by have := p.depth_large; omega
  have hh : p.T=2*2^(p.depth-1) := by
    unfold T
    conv_lhs => rw [q,pow_succ,Nat.mul_comm]
  rw [hh,Nat.mul_assoc]
  exact congrArg (2*·) h
theorem grid_times {i : ℕ} (hi : p.period ≤ i) :
    p.T*p.clock.time (i-p.gridAge) = p.clock.time i ∧
    p.T^4*p.clock.time (i-p.gridEnd) = p.clock.time i := by
  refine ⟨p.reverse_time ((p.gridAge_le_end.trans p.gridEnd_le_period).trans hi),?_⟩
  have h := p.reverse_time (p.gridEnd_le_period.trans hi)
  change 2^(4*p.depth)*p.clock.time (i-p.gridEnd)=_ at h
  rwa [Nat.mul_comm 4,pow_mul] at h

theorem stale_time {i : ℕ} (hi : p.period ≤ i) :
    p.clock.time (i-p.period) ≤ p.clock.step (i-p.gridAge) := by
  have e : (i-p.period)+(19*p.depth+10)*p.N=i-p.gridAge := by
    have eq : (19*p.depth+10)*p.N+p.gridAge=p.period := by unfold gridAge period; ring
    omega
  rw [←e,show (19*p.depth+10)*p.N = (19*p.depth+10)*p.clock.N from rfl,p.clock.step_shift]
  have hN : 2*p.N ≤ 2^(19*p.depth+10) := by
    change 2*(2^p.depth)^8 ≤ _
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (p.clock.step_bounds _).2.trans (Nat.mul_le_mul_right _ hN)

theorem recent_time (i : ℕ) : p.clock.time i-p.clock.time (i-p.waitAge) ≤ p.waitAge*p.clock.step i := by
  have h := p.clock.mass_Ico (Nat.sub_le i p.waitAge)
  have sh := sum_le_sum (s := Ico (i-p.waitAge) i) (f := p.clock.step) (g := fun _ => p.clock.step i)
    (fun j hj => p.clock.step_mono (mem_Ico.mp hj).2.le)
  simp only [sum_const,Nat.card_Ico,smul_eq_mul] at sh
  have h' := sh.trans (Nat.mul_le_mul_right _ (show i-(i-p.waitAge) ≤ p.waitAge by omega))
  omega

theorem seed_budget (i : ℕ) : 100*p.period+100*(p.data.L+5)+100 ≤ p.clock.step i := by
  apply le_trans _ (Nat.le_mul_of_pos_right p.clock.seed (by positivity : 0 < 2^(i/p.clock.N)))
  change 100*p.period+100*(16*p.BX+5)+100 ≤ 1000000*(p.N+1)*(p.period+1)*(p.BX+1)
  nlinarith only [Nat.zero_le (p.N*p.period*p.BX),Nat.zero_le (p.N*p.period),
    Nat.zero_le (p.N*p.BX),Nat.zero_le (p.period*p.BX),Nat.zero_le p.N,Nat.zero_le p.period,Nat.zero_le p.BX]

theorem reserve (i : ℕ) :
    1000000*(p.T+1)^3*p.clock.step i ≤ p.clock.time i := by
  apply le_trans _ (p.clock.step_bounds i).1
  apply Nat.mul_le_mul_right
  have ub := Nat.pow_le_pow_left (show p.T+1 ≤ 2*p.T by have := p.T_large; omega) 3
  have lo : 8000000 ≤ p.T^5 := (by decide : 8000000 ≤ 1024^5).trans (Nat.pow_le_pow_left p.T_large _)
  calc
    _ ≤ 1000000*(2*p.T)^3 := Nat.mul_le_mul_left _ ub
    _ = 8000000*p.T^3 := by ring
    _ ≤ p.T^5*p.T^3 := Nat.mul_le_mul_right _ lo
    _ = _ := by rw [←pow_add]; rfl

/-- The exact mass identity uses the two dyadic retirement times. -/
theorem naked_mass_eq {i : ℕ} (hi : p.period ≤ i) :
    p.T * p.mass (p.naked i) + 2*(p.T+1)*p.T*p.clock.time (i-p.period) =
    3*(p.T+1)*p.clock.time i +
    2*(p.T+1)*p.T*(p.clock.time i-p.clock.time (i-p.waitAge)) := by
  have h := p.mass_add i
  rw [p.mass_aux,p.mass_window hi] at h
  have eq₁ := Nat.sub_add_cancel (p.clock.time_strict.monotone (Nat.sub_le i p.period))
  have eq₂ := Nat.sub_add_cancel (p.clock.time_strict.monotone
    (Nat.sub_le_sub_left (p.wait_le_retire false) i))
  have eq₃ := Nat.sub_add_cancel (p.clock.time_strict.monotone
    (Nat.sub_le_sub_left (p.wait_le_retire true) i))
  have eq₄ := Nat.sub_add_cancel (p.clock.time_strict.monotone (Nat.sub_le i p.waitAge))
  obtain ⟨r₁,r₂⟩ := p.retired_times hi
  linear_combination (norm := ring_nf)
    p.T*h + (p.T+1)*(r₁+r₂) + (p.T+1)*p.T*(2*eq₁-eq₂-eq₃-2*eq₄)

end BoundedRank.Calendar.Parameters
