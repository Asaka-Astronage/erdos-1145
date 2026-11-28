import Clock
import ProductBasis
import Schedule

noncomputable section
open Finset
namespace BoundedRank.Calendar

/-- Two synchronized preparations, with retirement at ages uN and (u-1)N. -/
structure Parameters where
  depth : ℕ
  depth_large : 10 ≤ depth

namespace Parameters
variable (p : Parameters)
def T := 2^p.depth
def N := p.T^8
def waitAge := 1000*p.T
def gridAge := p.depth*p.N
def retire (b : Bool) := if b then (p.depth-1)*p.N else p.gridAge
def gridEnd := (4*p.depth)*p.N
def period := (20*p.depth+10)*p.N
theorem T_pos : 0 < p.T := by unfold T; positivity
theorem T_large : 1024 ≤ p.T := Nat.pow_le_pow_right (by decide : 0 < 2) p.depth_large
theorem N_pos : 0 < p.N := pow_pos p.T_pos _
theorem period_pos : 0 < p.period := Nat.mul_pos (by omega) p.N_pos

def prime (i : ℕ) := Nat.nth Nat.Prime (i+2)
theorem prime_prime (i : ℕ) : (prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
theorem prime_strict : StrictMono prime :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (fun _ _ h => Nat.add_lt_add_right h 2)
theorem prime_large (i : ℕ) : 5 ≤ prime i :=
  (show 5 = prime 0 from Nat.nth_prime_two_eq_five.symm).trans_le
    (prime_strict.monotone (Nat.zero_le i))

abbrev Birth := ℕ × Bool
def offset (b : Bool) := if b then 2 else 0
def slot (i : Birth) := 4*(i.1%p.period)+offset i.2
def primeD (i : Birth) := prime (p.slot i)
def primeE (i : Birth) := prime (p.slot i+1)
def R := prime (4*p.period)
def baseExp := 20+p.R^(4*p.period+4)
def H := 3^p.baseExp
/-- Bounds are deliberately loose. The initial interval length can absorb them. -/
def BX := 100*p.R^(4*p.period+8)*p.H^(4*(p.T+1)+2)
def clock : Clock where
  N := p.N
  seed := 1000000 * (p.N+1) * (p.period+1) * (p.BX+1)
  N_pos := p.N_pos
  seed_pos := by positivity

def now (k : ℕ) := p.clock.absTime p.period k
def blk (k : ℕ) := p.clock.block p.period k
def index (k : ℕ) := p.period + p.blk k
def absoluteIndex (v : ℕ) := p.period+v
def endStage (v : ℕ) := p.clock.last p.period v

def rounded (r y : ℕ) := r ^ Nat.clog r (p.H^y)
def weight (j : ℕ) := (p.T+1)*p.clock.step j
def growing (k : ℕ) := (p.T+1) * min (p.clock.step (p.index k))
  (p.clock.step (p.index k - p.period) + (p.now k - p.clock.time (p.index k)))
def D (i : Birth) (y : ℕ) := p.rounded (p.primeD i) y
def E (i : Birth) (y : ℕ) := p.rounded (p.primeE i) y

def family (s : Finset ℕ) (b : Bool) : Finset Birth := s ×ˢ {b}
def activeFamily (i : ℕ) (b : Bool) := family (Ico (i-p.retire b) (i-p.waitAge)) b
def aux (i : ℕ) := p.activeFamily i false ∪ p.activeFamily i true
def gridSet (i : ℕ) : Finset Birth := Ico (i-p.gridEnd) (i-p.gridAge) ×ˢ univ
def window (i : ℕ) : Finset Birth := Ico (i-p.period) i ×ˢ univ
def naked (i : ℕ) := p.window i \ p.aux i
def atWeight (k : ℕ) (i : Birth) := if i.1=p.index k-p.period then p.growing k else p.weight i.1

def d (k : ℕ) := ∏ i ∈ p.naked (p.index k), p.D i (p.atWeight k i)
def e (k : ℕ) := ∏ i ∈ p.naked (p.index k), p.E i (p.atWeight k i)
def q (k : ℕ) := 3 * p.H^(p.now k)
def twoPower (k : ℕ) := 2 ^ Nat.clog 2 (p.e k*p.q k / p.d k + 1)
def full (i : Birth) := p.D i (p.weight i.1) * p.E i (p.weight i.1)
def grid (v : ℕ) := ∏ i ∈ p.gridSet (p.absoluteIndex v), p.full i

theorem H_large : 16 ≤ p.H := by
  exact (by decide : 16 ≤ 3^20).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
theorem slot_lt (i : Birth) : p.slot i+1 < 4*p.period := by
  have := Nat.mod_lt i.1 p.period_pos
  cases i with | mk j b => cases b <;> simp_all [slot,offset] <;> omega
theorem primeD_le (i : Birth) : p.primeD i ≤ p.R :=
  prime_strict.monotone (by have := p.slot_lt i; omega)
theorem primeE_le (i : Birth) : p.primeE i ≤ p.R :=
  prime_strict.monotone (p.slot_lt i).le
theorem rounded_bounds {r : ℕ} (hr : 1 < r) (y : ℕ) :
    p.H^y ≤ p.rounded r y ∧ p.rounded r y ≤ r*p.H^y := by
  refine ⟨Nat.le_pow_clog hr _,?_⟩
  unfold rounded
  cases hc : Nat.clog r (p.H^y) with
  | zero =>
    have := Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 16) p.H_large) (n := y)
    simp only [pow_zero]
    exact Nat.mul_pos (by omega) this
  | succ t =>
    rw [pow_succ, Nat.mul_comm]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_lt_of_lt_clog (hc ▸ Nat.lt_succ_self t)).le

def factor (i : Birth) : Factor p.R where
  D := p.D i (p.weight i.1)
  E := p.E i (p.weight i.1)
  cop := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_primes (prime_prime _) (prime_prime _)).mpr
      (prime_strict.injective.ne (by omega))
  loD := by
    apply le_trans _ (p.rounded_bounds (show 1 < p.primeD i from (by decide : 1 < 5).trans_le (prime_large _)) _).1
    have hw : 1 ≤ p.weight i.1 := Nat.mul_pos (Nat.succ_pos _) (p.clock.step_pos _)
    exact p.H_large.trans ((show p.H^1 = p.H from pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (by have := p.H_large; omega) hw))
  loE := by
    apply le_trans _ (p.rounded_bounds (show 1 < p.primeE i from (by decide : 1 < 5).trans_le (prime_large _)) _).1
    have hw : 1 ≤ p.weight i.1 := Nat.mul_pos (Nat.succ_pos _) (p.clock.step_pos _)
    exact p.H_large.trans ((show p.H^1 = p.H from pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (by have := p.H_large; omega) hw))
  hiD := (p.rounded_bounds (show 1 < p.primeD i from (by decide : 1 < 5).trans_le (prime_large _)) _).2.trans
    (Nat.mul_le_mul (p.primeD_le i) (p.rounded_bounds ((by decide : 1 < 5).trans_le (prime_large _)) _).1)
  hiE := (p.rounded_bounds (show 1 < p.primeE i from (by decide : 1 < 5).trans_le (prime_large _)) _).2.trans
    (Nat.mul_le_mul (p.primeE_le i) (p.rounded_bounds ((by decide : 1 < 5).trans_le (prime_large _)) _).1)

def auxFactor (v : ℕ) (i : p.aux (p.absoluteIndex v)) := p.factor i.val
noncomputable def data : StageData where
  block := p.blk
  last := p.endStage
  block_mono := p.clock.block_mono _
  block_last := p.clock.block_last _
  le_last_block := p.clock.le_last_block _
  d := p.d
  e := p.e
  p := p.twoPower
  q := p.q
  modulus := fun v => ProductBasis.M (p.auxFactor v)
  grid := p.grid
  basis := fun v => ProductBasis.C (p.auxFactor v)
  sumBound := pairBound p.R ^ (2*p.period)
  BX := p.BX

end Parameters
end BoundedRank.Calendar
