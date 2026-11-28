module

public import Cofinite

@[expose] public section

namespace Erdos1145.Construction

theorem width_mono {i j : ℕ} (h : i ≤ j) : width i ≤ width j := by
  have := Nat.sqrt_le_sqrt h
  unfold width
  omega

/-- A nearby pair spans at most one jump of odd width. -/
theorem nearby_width {i j : ℕ} (hi : first ≤ i) (hij : i ≤ j)
    (near : 2*(j-i) ≤ width j) : width j=width i ∨ width j=width i+2 := by
  have hmono := width_mono hij
  have hw := width_spec hi
  have hj := width_spec (hi.trans hij)
  have hlo : (width j)^2 ≤ j := (Nat.pow_le_pow_left hj.2.1 2).trans (Nat.sqrt_le' j)
  have hup : i < (width i+2)^2 := Nat.sqrt_lt'.mp (by omega)
  have hgap : width j ≤ width i+2 := by
    by_contra! h
    have he : width i+2 ≤ width j-1 := by omega
    have hsq := Nat.pow_le_pow_left he 2
    have hsub : width j-1+1=width j := by omega
    have hn : 2*(j-i)+2*i=2*j := by omega
    nlinarith only [hlo,hup,hsq,near,hn,congrArg (fun x : ℕ => x^2) hsub,hsub]
  unfold width at *
  omega

/-- When prefix lengths are reversed, the exceptional adjacent jump is the
only possibility in the nearby regime. Otherwise all scale and divisibility
hypotheses in the fixed-context representation count follow. -/
theorem nearby_scales {i j : ℕ} (hi : first ≤ i) (hij : i ≤ j)
    (near : 2*(j-i) ≤ width j) :
    (j=i+1 ∧ width j=width i+2) ∨
    (e i ≤ e j ∧ (m j=m i ∨ m j=4*m i) ∧
      ∃ D : ℕ, 0 < D ∧ m i=4^(e j-e i)*D) := by
  have hi' := (width_spec hi).2.1.trans (Nat.sqrt_le_self _)
  have hj' := (width_spec (hi.trans hij)).2.1.trans (Nat.sqrt_le_self _)
  have shapes := nearby_width hi hij near
  by_cases exc : j=i+1 ∧ width j=width i+2
  · exact Or.inl exc
  right
  have hlen : e i ≤ e j := by
    rcases shapes with h|h
    · unfold e; omega
    · have hne : i ≠ j := by intro he; rw [he] at h; omega
      unfold e; omega
  have hpow : 2*(e j-e i) ≤ width i := by unfold e at *; omega
  refine ⟨hlen,?_,2^(width i-2*(e j-e i)),pow_pos (by decide) _,?_⟩
  · rcases shapes with h|h
    · left; simp [m,h]
    · right; simp [m,h,pow_add,Nat.mul_comm]
  · let t := e j-e i
    have iden : (4:ℕ)^t=2^(2*t) := by rw [pow_mul]; rfl
    change 2^(width i)=4^t*2^(width i-2*t)
    rw [iden,←pow_add]
    congr 1
    omega

end Erdos1145.Construction
