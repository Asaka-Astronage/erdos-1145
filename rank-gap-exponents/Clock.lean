import StatementEps

namespace BoundedRank
namespace Calendar

/-- N equal intervals in each dyadic epoch. The interval lengths double
exactly at epoch boundaries. The positive multiplier sets the initial scale. -/
structure Clock where
  N : ℕ
  seed : ℕ
  N_pos : 0 < N
  seed_pos : 0 < seed

namespace Clock
variable (c : Clock)
def step (i : ℕ) := c.seed * 2^(i / c.N)
def time (i : ℕ) := c.step i * (c.N + i % c.N)
theorem step_pos (i : ℕ) : 0 < c.step i := by
  unfold step
  exact Nat.mul_pos c.seed_pos (by positivity)
theorem step_mono : Monotone c.step := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right h))
theorem time_succ (i : ℕ) : c.time (i+1) = c.time i + c.step i := by
  have hm := Nat.mod_lt i c.N_pos
  by_cases h : i % c.N + 1 < c.N
  · have hmod : (i+1) % c.N = i%c.N + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
    have hdiv : (i+1)/c.N = i/c.N := by
      have e := Nat.mod_add_div i c.N
      calc
        _ = (i % c.N + 1 + c.N*(i/c.N))/c.N := by congr 1; omega
        _ = _ := by rw [Nat.add_mul_div_left _ _ c.N_pos,Nat.div_eq_of_lt h,zero_add]
    simp only [time,step,hmod,hdiv]
    ring
  · have hb : i+1 = c.N*(i/c.N+1) := by
      have := Nat.mod_add_div i c.N
      rw [Nat.mul_add_one]
      omega
    have hmod : i % c.N + 1 = c.N := by omega
    simp only [time,step,hb,Nat.mul_mod_right,Nat.mul_div_cancel_left _ c.N_pos,
      Nat.add_zero,pow_succ]
    rw [← Nat.mul_add_one]
    have eq : c.N + i%c.N + 1 = 2*c.N := by omega
    rw [eq]
    ring
theorem time_strict : StrictMono c.time := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [c.time_succ]
  exact Nat.lt_add_of_pos_right (c.step_pos _)
theorem time_shift (a b : ℕ) : c.time (a+b*c.N) = 2^b*c.time a := by
  simp only [time,step,Nat.add_mul_div_right _ _ c.N_pos,Nat.add_mul_mod_self_right,pow_add]
  ring
theorem step_shift (a b : ℕ) : c.step (a+b*c.N) = 2^b*c.step a := by
  simp only [step,Nat.add_mul_div_right _ _ c.N_pos,pow_add]
  ring
theorem step_bounds (i : ℕ) : c.N * c.step i ≤ c.time i ∧ c.time i ≤ 2*c.N*c.step i := by
  have := Nat.mod_lt i c.N_pos
  unfold time
  constructor
  · rw [Nat.mul_comm c.N]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  · rw [Nat.mul_comm (2*c.N)]
    exact Nat.mul_le_mul_left _ (by omega)

theorem mass_Ico {a b : ℕ} (h : a ≤ b) :
    c.time a + ∑ j ∈ Finset.Ico a b, c.step j = c.time b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ← Nat.add_assoc, ih, c.time_succ]

/-- Offset the clock by m complete intervals to supply all initial generations. -/
def absTime (m k : ℕ) := c.time m + k
private theorem exists_block (m k : ℕ) : ∃ v, c.absTime m k < c.time (m+v+1) := by
  exact ⟨c.absTime m k, (show c.absTime m k < m+c.absTime m k+1 by omega).trans_le (c.time_strict.id_le _)⟩
def block (m k : ℕ) := Nat.find (c.exists_block m k)
def last (m v : ℕ) := c.time (m+v+1) - c.time m - 1
theorem upper (m k : ℕ) : c.absTime m k < c.time (m+c.block m k+1) := Nat.find_spec (c.exists_block m k)
theorem lower (m k : ℕ) : c.time (m+c.block m k) ≤ c.absTime m k := by
  cases eq : c.block m k with
  | zero => simp [absTime]
  | succ n =>
    have h := Nat.find_min (c.exists_block m k) (show n < c.block m k by omega)
    simpa [Nat.add_assoc] using Nat.le_of_not_gt h
theorem block_mono (m : ℕ) : Monotone (c.block m) := by
  intro k l h
  exact Nat.find_min' _ ((Nat.add_le_add_left h _).trans_lt (c.upper m l))
theorem block_of_mem {m k v : ℕ} (h₁ : c.time (m+v) ≤ c.absTime m k)
    (h₂ : c.absTime m k < c.time (m+v+1)) : c.block m k = v := by
  apply le_antisymm (Nat.find_min' (c.exists_block m k) h₂)
  change v ≤ c.block m k
  by_contra! h
  have e := c.time_strict.monotone (show m+c.block m k+1 ≤ m+v by omega)
  exact (not_lt_of_ge (e.trans h₁)) (c.upper m k)
theorem block_last (m v : ℕ) : c.block m (c.last m v) = v := by
  have h := c.time_strict (show m+v < m+v+1 by omega)
  have h' := c.time_strict.monotone (Nat.le_add_right m v)
  apply c.block_of_mem <;> unfold absTime last <;> omega
theorem le_last_block (m k : ℕ) : k ≤ c.last m (c.block m k) := by
  have h := c.upper m k
  unfold last absTime at *
  omega
theorem block_step (m k : ℕ) : c.block m (k+1) ≤ c.block m k + 1 := by
  apply Nat.find_min'
  have h := c.upper m k
  have h' := c.time_strict (show m+c.block m k+1 < m+(c.block m k+1)+1 by omega)
  unfold absTime at *
  omega

end Clock
end Calendar
end BoundedRank
