module

public import CoverageFilter

@[expose] public section

/-! Exact signed slopes of the retention tests, including at a change of width. -/
namespace Erdos1145.CoverageSlopes

inductive Row | same | adjacentSmall | jumpSmall | jumpLarge

/-- The constant-width larger block shares the same formula as the equal blocks.
The last field is the denominator as a multiple of m². -/
def coefficients (row : Row) (m a b : Int) : Int × Int × Int :=
  match row with
  | .same          => ((m+a)*(m+b), 1, 1)
  | .adjacentSmall => (4*(m+a)*(m+b), 4, 1)
  | .jumpSmall     => ((m+a)*(4*m+b), 4, 1)
  | .jumpLarge     => (4*(4*m+a)*(m+b), 1, 16)

/-- Multiplication by the positive denominator gives the manuscript's
uniform rational error bound of 16/m. Both step directions are allowed. -/
theorem slope_error (row : Row) (m a b dir : Int) (hm : 1 ≤ m)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hd : dir=1 ∨ dir= -1) :
    let v := coefficients row m a b
    let err := dir*(v.1-v.2.1*(v.2.2*m*m));
    -(16*v.2.2*m) ≤ err ∧ err ≤ 16*v.2.2*m := by
  cases row <;> rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hd with rfl|rfl <;> simp only [coefficients] <;> grind only

/-- The smaller block's plus-tag for an adjacent nonjump uses 4(m+1)²/m².
Its deviation from 4 is strictly greater than 6/m. -/
theorem six_is_too_small (m : Int) (hm : 1 ≤ m) :
    6*m < 4*(m+1)*(m+1)-4*m*m := by grind only

/-- Produce the exact floor test consumed by the survivor theorem, for any
initial numerator x and any of the rows, signs and directions. -/
def asFloorTest (row : Row) (m a b dir x : Int) (N : Nat) (hm : 16*(N:Int)<m)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hd : dir=1 ∨ dir= -1) :
    CoverageFilter.FloorTest N :=
  let v := coefficients row m a b
  let num := v.1
  let base := v.2.1
  let factor := v.2.2
  let den := factor*m*m
  let err := dir*(num-base*den)
  have hf : 0 < factor := by cases row <;> simp [factor, v, coefficients]
  have hfm := Int.mul_pos hf (show 0 < m by omega)
  have hbnd : -(16*factor*m) ≤ err ∧ err ≤ 16*factor*m := by
    have h := slope_error row m a b dir (by omega) ha hb hd
    cases row <;> exact h
  have habove := Int.mul_le_mul_of_nonneg_right hbnd.2 (show 0 ≤ (N:Int) by omega)
  have hbelow := Int.mul_le_mul_of_nonneg_right hbnd.1 (show 0 ≤ (N:Int) by omega)
  have hsize := Int.mul_lt_mul_of_pos_right hm hfm
  { x := x, slope := dir*base, slopes := by
      cases row <;> rcases hd with rfl|rfl <;> simp [base, v, coefficients]
    p := den, positive := Int.mul_pos hfm (by omega), error := err
    driftLower := by dsimp only [den]; grind only
    driftUpper := by dsimp only [den]; grind only }

theorem tag_value (row : Row) (m a b dir x : Int) (N : Nat) (hm : 16*(N:Int)<m)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hd : dir=1 ∨ dir= -1) (k : Nat) :
    (asFloorTest row m a b dir x N hm ha hb hd).tag k =
      (x+dir*(coefficients row m a b).1*k)/((coefficients row m a b).2.2*m*m) := by
  unfold CoverageFilter.FloorTest.tag asFloorTest
  congr 1
  grind only

end Erdos1145.CoverageSlopes
