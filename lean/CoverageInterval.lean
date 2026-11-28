module

public import Std

@[expose] public section

/-! The finite-interval lemma used before the four retention tests in §3. -/
namespace Erdos1145.CoverageInterval

private theorem bezout (m n : Nat) : ∃ a b : Int, (m.gcd n : Int) = m*a+n*b := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases hz : m = 0
    · subst m; exact ⟨0,1,by simp⟩
    obtain ⟨a,b,h⟩ := ih (n%m) (Nat.mod_lt _ (by omega)) m
    have hsplit : ((n%m : Nat) : Int) + (m : Int)*(n/m : Nat) = n := by
      exact_mod_cast Nat.mod_add_div n m
    refine ⟨b-(n/m : Nat)*a, a, ?_⟩
    rw [Nat.gcd_rec]
    grind only

private theorem rectangle {p q U V x a b : Int}
    (hp : 0 < p) (hq : 0 < q) (unit : 1 = p*a+q*b)
    (hU : q-1 ≤ U) (hV : p-1 ≤ V)
    (hx0 : p*q ≤ x) (hx1 : x ≤ U*p+V*q-p*q) :
    ∃ t s, 0 ≤ t ∧ t ≤ U ∧ 0 ≤ s ∧ s ≤ V ∧ x = p*t+q*s := by
  let s₀ := b*x%p
  let t₀ := a*x+q*(b*x/p)
  have hs₀ : 0 ≤ s₀ := Int.emod_nonneg _ (by omega)
  have hs₁ : s₀ < p := Int.emod_lt_of_pos _ hp
  have hsum : x = p*t₀+q*s₀ := by
    have hs := Int.emod_add_mul_ediv (b*x) p
    have hunit := congrArg (fun z : Int => z*x) unit
    dsimp [t₀,s₀]
    grind only
  have hpt : 0 ≤ p*t₀ := by
    have := Int.mul_lt_mul_of_pos_left hs₁ hq
    grind only
  have ht₀ : 0 ≤ t₀ := Int.le_of_mul_le_mul_left (by simpa using hpt) hp
  by_cases ht : t₀ ≤ U
  · exact ⟨t₀,s₀,ht₀,ht,hs₀,by omega,hsum⟩
  let shift := (U-t₀)/q
  let t := t₀+q*shift
  let s := s₀-p*shift
  have hrem := Int.emod_add_mul_ediv (U-t₀) q
  have hr0 := Int.emod_nonneg (U-t₀) (by omega : q ≠ 0)
  have hr1 := Int.emod_lt_of_pos (U-t₀) hq
  have hT : U-q+1 ≤ t ∧ t ≤ U := by dsimp [t,shift]; omega
  have hsh : shift ≤ 0 := (Int.ediv_le_iff_le_mul hq).2 (by omega)
  have hpsh := Int.mul_le_mul_of_nonneg_left hsh (Int.le_of_lt hp)
  have hS0 : 0 ≤ s := by dsimp [s]; omega
  have hS : x = p*t+q*s := by dsimp [t,s]; grind only
  have hTprod := Int.mul_le_mul_of_nonneg_left hT.1 (Int.le_of_lt hp)
  have hsle : q*s ≤ q*V := by grind only
  exact ⟨t,s,by omega,hT.2,hS0,Int.le_of_mul_le_mul_left hsle hq,hS⟩

/-- The whole consecutive run, for arbitrary positive coprime strides. -/
theorem consecutive_solutions (p q : Nat) (T U V x : Int)
    (hp : 0 < p) (hq : 0 < q) (hcop : p.gcd q = 1) (_hT : 0 ≤ T)
    (hU : (T+1)*q ≤ U) (hV : (T+1)*p ≤ V)
    (hx0 : (T+1)*p*q ≤ x) (hx1 : x ≤ U*p+V*q-(T+1)*p*q) :
    ∃ t s : Int, ∀ k : Int, 0 ≤ k → k ≤ T →
      0 ≤ t+q*k ∧ t+q*k ≤ U ∧ 0 ≤ s-p*k ∧ s-p*k ≤ V ∧
      x = p*(t+q*k)+q*(s-p*k) := by
  obtain ⟨a,b,hab⟩ := bezout p q
  rw [hcop] at hab
  have hp' : 0 < (p : Int) := by omega
  have hq' : 0 < (q : Int) := by omega
  obtain ⟨t,s,ht0,ht1,hs0,hs1,heq⟩ := rectangle
    (U := U-T*q) (V := V-T*p) (x := x-T*p*q) hp' hq' hab
    (by grind only) (by grind only) (by grind only) (by grind only)
  refine ⟨t,s+T*p,?_⟩
  intro k hk hkT
  have hpk := Int.mul_le_mul_of_nonneg_left hkT (Int.le_of_lt hp')
  have hqk := Int.mul_le_mul_of_nonneg_left hkT (Int.le_of_lt hq')
  have hp0 := Int.mul_nonneg (Int.le_of_lt hp') hk
  have hq0 := Int.mul_nonneg (Int.le_of_lt hq') hk
  grind only

end Erdos1145.CoverageInterval
