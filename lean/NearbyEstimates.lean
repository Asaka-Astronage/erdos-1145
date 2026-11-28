module

public import Std

@[expose] public section

/-!
# The signed error in the nearby-block argument for Erdős #1145

All inequalities are statements about integers. Multiplying the rational error
bounds in §6.2 by their positive denominators avoids a real-number library.
-/
namespace Erdos1145.Estimates

/-- Euclidean division by the common coarse scale recovers (1) and the low carry.
Here N is the sum after the common bottom digits have been discarded. -/
theorem deriveEquations (N Q D m C Z γ s t τ l h : Int)
    (hQ : 0 < Q) (hm : m = Q*D) (ht : t = Q*τ+l)
    (hl0 : 0 ≤ l) (hl : l < Q) (hh0 : 0 ≤ h) (hh : h < Q)
    (hγ : γ = -1 ∨ γ = 1)
    (hsum : N = Q*(C*(Z*m)^2 + (Z*m-γ)*s) + C*m^2+(m+γ)*t+h) :
    ∃ ε k : Int, -1 ≤ ε ∧ ε ≤ 1 ∧
      γ*l+h = N%Q + ε*Q ∧
      C*γ*D+(Z+1)*γ*τ+Z*D*l+Z*ε =
        (Z*(N/Q-C*(Z*m)^2))%(Z*m-γ) + k*(Z*m-γ) := by
  let ξ := γ*l+h
  let ε := ξ/Q
  let E := C*γ*D+(Z+1)*γ*τ+Z*D*l+Z*ε
  let M := Z*m-γ
  let A := C*(Z*m)^2 + M*s + C*m*D + (m+γ)*τ + D*l
  have hsplit : N = ξ+Q*A := by
    dsimp [ξ, A, M]
    rw [hsum, ht, hm]
    grind only
  have hR : N%Q = ξ%Q := by rw [hsplit, Int.add_mul_emod_self_left]
  have hquot : N/Q = ε+A := by
    rw [hsplit, Int.add_mul_ediv_left _ _ (by omega)]
  have hres : (Z*(N/Q-C*(Z*m)^2))%M = E%M := by
    have heq : Z*(N/Q-C*(Z*m)^2) = E+M*(Z*s+C*D+τ) := by
      rw [hquot]
      dsimp [A, E, M]
      grind only
    rw [heq, Int.add_mul_emod_self_left]
  have hx : -Q ≤ ξ ∧ ξ < 2*Q := by
    dsimp [ξ]
    rcases hγ with rfl | rfl <;> omega
  have he0 : -1 ≤ ε := (Int.le_ediv_iff_mul_le hQ).2 (by omega)
  have he2 : ε < 2 := (Int.ediv_lt_iff_lt_mul hQ).2 hx.2
  refine ⟨ε, E/M, he0, by omega, ?_, ?_⟩
  · rw [hR]
    exact (Int.emod_add_ediv_mul ξ Q).symm
  · change E = (Z*(N/Q-C*(Z*m)^2))%M + E/M*M
    rw [hres, Int.emod_add_ediv_mul]

/-- The signed displacement inferred from (1), with all denominators cleared. -/
theorem displacementIdentity (C Z γ m D Q τ l ε ρ k T U B : Int)
    (hγ : γ = -1 ∨ γ = 1) (hm : m = Q*D)
    (heq : C*γ*D+(Z+1)*γ*τ+Z*D*l+Z*ε = ρ+k*(Z*m-γ))
    (hρ : ρ = Z*D*T+U) (hB : B = -γ*(l-T-k*Q)) :
    Z*D*B = C*D+(Z+1)*τ-γ*U+γ*Z*ε+k := by
  rcases hγ with rfl | rfl <;> rw [hm, hρ] at heq <;> rw [hB] <;> grind only

/-- The low congruence does not require a sign convention for Euclidean carry. -/
theorem digitCongruence (γ l h R ε Q T k B : Int)
    (heq : γ*l+h = R+ε*Q) (hB : B = -γ*(l-T-k*Q)) :
    h%Q = (R-γ*T+B)%Q := by
  have hh : h = (R-γ*T+B)+Q*(ε-γ*k) := by rw [hB]; grind only
  rw [hh, Int.add_mul_emod_self_left]

/-- Rounding the actual tag changes C + floor(t/m) by at most one.
The hypothesis t < m² follows from m ≥ 2C and t < 2Cm. -/
theorem tagRounding (C m γ t H : Int) (hm : 0 < m)
    (ht0 : 0 ≤ t) (ht : t < m*m) (hγ : γ = -1 ∨ γ = 1)
    (hH : H = (C*m^2+(m+γ)*t)/(m*m)) :
    -1 ≤ H-C-t/m ∧ H-C-t/m ≤ 1 := by
  let r := t%m
  let a := t/m
  let E := r*m + γ*t
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr : r < m := Int.emod_lt_of_pos _ hm
  have hrm0 : 0 ≤ r*m := Int.mul_nonneg hr0 (by omega)
  have hrm : r*m < m*m := Int.mul_lt_mul_of_pos_right hr hm
  have hmm : 0 < m*m := Int.mul_pos hm hm
  have hE : -(m*m) ≤ E ∧ E < 2*(m*m) := by
    dsimp [E]
    rcases hγ with rfl | rfl <;> omega
  have htm : t*m = (a*m+r)*m := by
    change t*m = (t/m*m+t%m)*m
    rw [Int.ediv_mul_add_emod]
  have hsplit : C*m^2+(m+γ)*t = E+(m*m)*(C+a) := by
    dsimp [E]
    grind only
  have hfloor : H = E/(m*m)+(C+a) := by
    rw [hH, hsplit, Int.add_mul_ediv_left _ _ (by omega)]
  have he0 : -1 ≤ E/(m*m) := (Int.le_ediv_iff_mul_le hmm).2 (by omega)
  have he2 : E/(m*m) < 2 := (Int.ediv_lt_iff_lt_mul hmm).2 hE.2
  change -1 ≤ H-C-a ∧ H-C-a ≤ 1
  omega

/-- Measuring the rounded tag against the *unrounded* quotient τ/D. -/
theorem tagEstimate (C m D Q γ t τ l H : Int)
    (hQ : 0 < Q) (hD : 0 < D) (hm : m = Q*D) (hCm : 2*C ≤ m)
    (ht0 : 0 ≤ t) (ht : t < 2*C*m) (hsplit : t = Q*τ+l)
    (hl0 : 0 ≤ l) (hl : l < Q) (hγ : γ = -1 ∨ γ = 1)
    (hH : H = (C*m^2+(m+γ)*t)/(m*m)) :
    -(2*D) < (H-C)*D-τ ∧ (H-C)*D-τ ≤ D := by
  have hm0 : 0 < m := hm ▸ Int.mul_pos hQ hD
  have htq : t/Q = τ := by
    rw [hsplit, Int.add_comm, Int.add_mul_ediv_left _ _ (by omega),
        Int.ediv_eq_zero_of_lt hl0 hl, Int.zero_add]
  have ha : t/m = τ/D := by
    rw [← htq, Int.ediv_ediv, ← hm]
    simp [show ¬ Q < 0 by omega]
  have hsmall : t < m*m := Int.lt_of_lt_of_le ht
    (Int.mul_le_mul_of_nonneg_right hCm (by omega))
  obtain ⟨hlo, hhi⟩ := tagRounding C m γ t H hm0 ht0 hsmall hγ hH
  rw [ha] at hlo hhi
  have hlo' := Int.mul_le_mul_of_nonneg_right (show H-C ≥ τ/D-1 by omega) (Int.le_of_lt hD)
  have hhi' := Int.mul_le_mul_of_nonneg_right (show H-C ≤ τ/D+1 by omega) (Int.le_of_lt hD)
  have ha0 := Int.ediv_mul_le τ (by omega : D ≠ 0)
  have ha1 := Int.lt_ediv_add_one_mul_self τ hD
  simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hlo' hhi' ha1 ⊢
  omega

/-- In the range D ≥ 100C the error term in the displacement identity
has absolute value strictly less than (Z+1)D. -/
theorem displacementError (C Z γ D τ ε k U B : Int)
    (hC : 1 ≤ C) (hD : 100*C ≤ D) (hZ : Z = 1 ∨ Z = 4)
    (hγ : γ = -1 ∨ γ = 1) (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1)
    (hk0 : -(50*C) ≤ k) (hk1 : k ≤ 50*C) (hU0 : 0 ≤ U) (hU : U < Z*D)
    (heq : Z*D*B = C*D+(Z+1)*τ-γ*U+γ*Z*ε+k) :
    -((Z+1)*D) < Z*D*B-C*D-(Z+1)*τ ∧
      Z*D*B-C*D-(Z+1)*τ < (Z+1)*D := by
  rw [heq]
  rcases hZ with rfl | rfl <;> rcases hγ with rfl | rfl <;> omega

/-- Inequalities (3), expressed over integers, in the original normalization.
The input tag and error estimates arise respectively from tagEstimate and
displacementError. No bounds on digits of either mask are needed here. -/
theorem nearbyEstimates (C Z D τ H B : Int)
    (hC : 1 ≤ C) (hD : 0 < D) (hZ : Z = 1 ∨ Z = 4)
    (hτ0 : 0 ≤ τ) (hτ : τ < 2*C*D)
    (ht0 : -(2*D) < (H-C)*D-τ) (ht1 : (H-C)*D-τ ≤ D)
    (he0 : -((Z+1)*D) < Z*D*B-C*D-(Z+1)*τ)
    (he1 : Z*D*B-C*D-(Z+1)*τ < (Z+1)*D) :
    (-8*Z < Z*(B+C)-(Z+1)*H ∧ Z*(B+C)-(Z+1)*H < 8*Z) ∧
    (-10*C < B ∧ B < 10*C) := by
  have hCD : D ≤ C*D := by simpa using
    (Int.mul_le_mul_of_nonneg_right hC (Int.le_of_lt hD))
  have h' : (-8*Z)*D < (Z*(B+C)-(Z+1)*H)*D ∧
      (Z*(B+C)-(Z+1)*H)*D < (8*Z)*D ∧
      (-10*C)*D < B*D ∧ B*D < (10*C)*D := by
    rcases hZ with rfl | rfl <;> grind only
  exact ⟨⟨Int.lt_of_mul_lt_mul_right h'.1 (Int.le_of_lt hD),
      Int.lt_of_mul_lt_mul_right h'.2.1 (Int.le_of_lt hD)⟩,
    ⟨Int.lt_of_mul_lt_mul_right h'.2.2.1 (Int.le_of_lt hD),
      Int.lt_of_mul_lt_mul_right h'.2.2.2 (Int.le_of_lt hD)⟩⟩

/-- The carry-corrected displacement is one of the offsets tested by the tag. -/
theorem forbiddenOffset (C Z H B b : Int) (hZ : Z = 1 ∨ Z = 4)
    (hb0 : -2 ≤ b) (hb1 : b ≤ 2)
    (he0 : -8*Z < Z*(B+C)-(Z+1)*H) (he1 : Z*(B+C)-(Z+1)*H < 8*Z) :
    -12 ≤ (B-b)-((Z+1)*H/Z-C) ∧ (B-b)-((Z+1)*H/Z-C) ≤ 12 := by
  rcases hZ with rfl | rfl <;> omega

/-- The low residue in the normalized sum is the length-L prefix of
the fixed number (n mod Pⱼ)/Pⱼ when Pⱼ = Q P. -/
theorem residuePrefix (n P Q : Int) (hP : 0 < P) (hQ : 0 < Q) :
    (n/P)%Q = (Q*(n%(Q*P)))/(Q*P) := by
  rw [Int.mul_ediv_mul_of_pos _ _ hQ, Int.emod_def, Int.emod_def]
  rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt hP), Int.mul_comm P Q]
  have heq : n-Q*P*(n/(Q*P)) = n+P*(-Q*(n/(Q*P))) := by grind only
  rw [heq, Int.add_mul_ediv_left _ _ (by omega)]
  grind only

/-- With m = QD the quotient used for T is the prefix of the fixed ρ/mⱼ. -/
theorem quotientPrefix (ρ Z D Q : Int) (hQ : 0 < Q) :
    ρ/(Z*D) = Q*ρ/(Z*(Q*D)) := by
  rw [show Z*(Q*D) = Q*(Z*D) by grind only, Int.mul_ediv_mul_of_pos _ _ hQ]

end Erdos1145.Estimates
