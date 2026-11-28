import StatementEps
import FiniteBasis

open Finset Filter
namespace BoundedRank

/-- Stage and interval data. Only the auxiliary modulus, the basis and the grid
are constant on an interval. Both bare moduli may grow inside an interval. -/
structure StageData where
  block : ℕ → ℕ
  last : ℕ → ℕ
  block_mono : Monotone block
  block_last : ∀ v, block (last v) = v
  le_last_block : ∀ k, k ≤ last (block k)
  d : ℕ → ℕ
  e : ℕ → ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  modulus : ℕ → ℕ
  grid : ℕ → ℕ
  basis : (v : ℕ) → Finset (ZMod (modulus v))
  sumBound : ℕ
  BX : ℕ

namespace StageData
variable (S : StageData)
def P (k : ℕ) := S.d k * S.p k
def Q (k : ℕ) := S.e k * S.q k
abbrev M (k : ℕ) := S.modulus (S.block k)
def G (k : ℕ) := S.grid (S.block k)
def C (k : ℕ) := S.basis (S.block k)
def u (k : ℕ) := S.P k * S.Q k
def X (k : ℕ) := S.M k * S.u k
def L := 16 * S.BX
def B₀ := 2 * (S.L + 1)
def K₀ := 2 * S.B₀ + 1
end StageData

/-- Arithmetic hypotheses used by the selection, independent of any mixed-stage count. -/
structure Schedule extends StageData where
  p_pos : ∀ k, 0 < p k
  q_pos : ∀ k, 0 < q k
  d_pos : ∀ k, 0 < d k
  e_pos : ∀ k, 0 < e k
  d_odd : ∀ k, Odd (d k)
  e_three : ∀ k, (e k).Coprime 3
  p_next : ∀ k, 8 * p k ∣ p (k+1)
  q_next : ∀ k, 3 * q k ∣ q (k+1)
  three_dvd_q : ∀ k, 3 ∣ q k
  modulus_pos : ∀ v, 0 < modulus v
  grid_pos : ∀ v, 0 < grid v
  balanced : ∀ k, 1 ≤ k → toStageData.Q k < toStageData.P k ∧
    toStageData.P k < 2 * toStageData.Q k
  PQ_cop_all : ∀ j k, (toStageData.P j).Coprime (toStageData.Q k)
  aux_coprime : ∀ k, 1 ≤ k → (toStageData.u k).Coprime (toStageData.M k)
  grid_dvd : ∀ k, 1 ≤ k → toStageData.G k ∣ toStageData.u k
  grid_wide : ∀ k, 1 ≤ k → 2 * toStageData.P k < toStageData.G k
  sum_spec : ∀ v z, 0 < (sumPairs (basis v) z).card ∧ (sumPairs (basis v) z).card ≤ sumBound
  BX_pos : 0 < BX
  X_growth : ∀ k, 2 * toStageData.X k ≤ toStageData.X (k+1)
  X_step : ∀ k, toStageData.X (k+1) ≤ BX * toStageData.X k
  refineQ : ∀ k, block (k+1) = block k →
    ∃ t ≥ 8, toStageData.Q (k+1) = toStageData.Q k*t ∧ t.Coprime (toStageData.M k*toStageData.P k)
  refineP : ∀ k, block (k+1) = block k →
    ∃ t ≥ 8, toStageData.P (k+1) = toStageData.P k*t ∧ t.Coprime (toStageData.M k*toStageData.Q k)

namespace Schedule
open StageData
variable (S : Schedule)
theorem P_pos (k : ℕ) : 0 < S.P k := Nat.mul_pos (S.d_pos _) (S.p_pos _)
theorem Q_pos (k : ℕ) : 0 < S.Q k := Nat.mul_pos (S.e_pos _) (S.q_pos _)
theorem M_pos (k : ℕ) : 0 < S.M k := S.modulus_pos _
instance (k : ℕ) : NeZero (S.M k) := ⟨(S.M_pos k).ne'⟩
theorem u_pos (k : ℕ) : 0 < S.u k := Nat.mul_pos (S.P_pos _) (S.Q_pos _)
theorem X_pos (k : ℕ) : 0 < S.X k := Nat.mul_pos (S.M_pos _) (S.u_pos _)
theorem G_pos (k : ℕ) : 0 < S.G k := S.grid_pos _
theorem Q_lt_P {k : ℕ} (hk : 1 ≤ k) : S.Q k < S.P k := (S.balanced k hk).1
theorem P_lt_twoQ {k : ℕ} (hk : 1 ≤ k) : S.P k < 2*S.Q k := (S.balanced k hk).2
theorem PQ_cop {k : ℕ} (_hk : 1 ≤ k) : (S.P k).Coprime (S.Q k) := S.PQ_cop_all k k
theorem uM_cop {k : ℕ} (hk : 1 ≤ k) : (S.u k).Coprime (S.M k) := S.aux_coprime k hk
theorem G_dvd_u {k : ℕ} (hk : 1 ≤ k) : S.G k ∣ S.u k := S.grid_dvd k hk
theorem coarse_wide {k : ℕ} (hk : 1 ≤ k) : 2*S.P k < S.G k := S.grid_wide k hk
theorem X_strict : StrictMono S.X := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := S.X_growth k
  have := S.X_pos k
  omega
theorem p_dvd {j k : ℕ} (hj : j ≤ k) : S.p j ∣ S.p k := by
  induction k, hj using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact ih.trans ((dvd_mul_left _ _).trans (S.p_next n))
theorem q_dvd {j k : ℕ} (hj : j ≤ k) : S.q j ∣ S.q k := by
  induction k, hj using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact ih.trans ((dvd_mul_left _ _).trans (S.q_next n))
theorem q_later {j k : ℕ} (hj : j < k) : 3*S.q j ∣ S.q k :=
  (S.q_next j).trans (S.q_dvd hj)
theorem p_later {j k : ℕ} (hj : j < k) : 8*S.p j ∣ S.p k :=
  (S.p_next j).trans (S.p_dvd hj)
theorem four_dvd_p {k : ℕ} (hk : 0 < k) : 4 ∣ S.p k :=
  (show 4 ∣ 8*S.p 0 from dvd_mul_of_dvd_left (by decide) _).trans (S.p_later hk)
theorem four_dvd_P {k : ℕ} (hk : 0 < k) : 4 ∣ S.P k :=
  dvd_mul_of_dvd_right (S.four_dvd_p hk) _
theorem three_dvd_Q (k : ℕ) : 3 ∣ S.Q k := dvd_mul_of_dvd_right (S.three_dvd_q _) _
theorem basis_lifts {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∃ c < S.M k, ∃ d < S.M k,
      (S.u k : ZMod (S.M k))*c ∈ S.C k ∧ (S.u k : ZMod (S.M k))*d ∈ S.C k ∧
      c+d ≡ r [MOD S.M k] := by
  let u : ZMod (S.M k) := S.u k
  have unit : IsUnit u := (ZMod.isUnit_iff_coprime ..).mpr (S.uM_cop hk)
  have hpos : 0 < (sumPairs (S.C k) (u*(r : ZMod (S.M k)))).card :=
    (S.sum_spec _ _).1
  obtain ⟨⟨a,b⟩,hp⟩ := card_pos.mp hpos
  obtain ⟨ha,hb,he⟩ := mem_sumPairs.mp hp
  have inv (x : ZMod (S.M k)) : u*((u⁻¹*x).val:ℕ) = x := by
    rw [ZMod.natCast_zmod_val,←mul_assoc,ZMod.mul_inv_of_unit _ unit,one_mul]
  refine ⟨_,ZMod.val_lt (u⁻¹*a),_,ZMod.val_lt (u⁻¹*b),?_,?_,?_⟩
  · exact (inv a).symm ▸ ha
  · exact (inv b).symm ▸ hb
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    apply unit.mul_left_cancel
    rw [Nat.cast_add,mul_add,inv,inv]
    exact he


end Schedule
end BoundedRank
