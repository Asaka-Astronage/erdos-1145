import Std

namespace Erdos1145Audit

/-- Upper digits may be extracted before or after modular wraparound,
    even when the unreduced value and the carry are negative. -/
theorem upperDigits (x y p q : Int) (hp : 0 < p) (hq : 0 < q) :
    ((q*x+y) % (p*q))/q = (x+y/q)%p := by
  let z := x+y/q
  let r := y%q
  have hcanon : q*x+y = (q*(z%p)+r)+(p*q)*(z/p) := by
    calc
      q*x+y = q*x + (y/q*q + y%q) := by rw [Int.ediv_mul_add_emod]
      _ = q*z+r := by
        dsimp [z, r]
        simp [Int.mul_add, Int.mul_comm, Int.add_comm, Int.add_left_comm]
      _ = q*(z/p*p+z%p)+r := by rw [Int.ediv_mul_add_emod]
      _ = _ := by
        simp [Int.mul_add, Int.mul_comm, Int.mul_left_comm,
          Int.add_left_comm, Int.add_comm]
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrl : r < q := Int.emod_lt_of_pos _ hq
  have hz0 : 0 ≤ z%p := Int.emod_nonneg _ (by omega)
  have hzl : z%p < p := Int.emod_lt_of_pos _ hp
  have hlo : 0 ≤ q*(z%p)+r := Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hq) hz0) hr0
  have hnext : q*(z%p+1) ≤ q*p :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hq)
  have hmid : q*(z%p)+r < q*(z%p+1) := by
    rw [Int.mul_add, Int.mul_one]
    exact Int.add_lt_add_left hrl _
  have hhi : q*(z%p)+r < p*q := by
    simpa [Int.mul_comm] using Int.lt_of_lt_of_le hmid hnext
  change ((q*x+y)%(p*q))/q = z%p
  rw [hcanon, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  rw [Int.add_comm, Int.add_mul_ediv_left r (z%p) (by omega)]
  rw [Int.ediv_eq_zero_of_lt hr0 hrl, Int.zero_add]

/-- The nearby-index argument only uses a uniformly bounded signed carry. -/
theorem carryRange (r u B scale : Int)
    (hscale : 0 < scale) (hr0 : 0 ≤ r) (hrr : r < scale)
    (hu0 : 0 ≤ u) (hur : u < scale)
    (hb0 : -scale < 2*B) (hb1 : 2*B < scale) :
    (-2 ≤ (r-u+B)/scale ∧ (r-u+B)/scale ≤ 2) ∧
    (-2 ≤ (r+u+B)/scale ∧ (r+u+B)/scale ≤ 2) := by
  simp only [Int.le_ediv_iff_mul_le hscale, Int.ediv_le_iff_le_mul hscale]
  omega

/-- Clearing the ratio of nearby block bases preserves the claimed
    coefficient of every digit and the sign of the carry. -/
theorem nearbyCongruence (Z C m D t l sign carry : Int) :
    (Z*(C*m*D+(m+sign)*t+D*l+carry)) % (Z*m-sign) =
    (C*sign*D+(Z+1)*sign*t+Z*D*l+Z*carry) % (Z*m-sign) := by
  have heq : Z*(C*m*D+(m+sign)*t+D*l+carry) =
    (C*sign*D+(Z+1)*sign*t+Z*D*l+Z*carry) + (Z*m-sign)*(C*D+t) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_left_comm, Int.mul_comm]
    omega
  rw [heq, Int.add_mul_emod_self_left]

/-- Pairing blocks of differing sizes leaves the signed digit expression
    sign*l+h below the quotient boundary. -/
theorem nearbyRawDigits (Q D C t l sign h : Int) :
    C*(Q*D)*(Q*D)+(Q*D+sign)*(Q*t+l)+h =
    Q*(C*(Q*D)*D+(Q*D+sign)*t+D*l)+(sign*l+h) := by
  simp only [Int.mul_add, Int.mul_left_comm, Int.mul_comm]
  omega

end Erdos1145Audit
