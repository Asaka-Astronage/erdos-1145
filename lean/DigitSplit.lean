module

public import Construction

@[expose] public section

namespace Erdos1145.Construction

open NearbyWidth

private theorem prepend {e : ℕ} {x b : ℤ} (h : Word .a e x) (hb : b=0 ∨ b=1) :
    Word .a (e+1) (b+4*x) := by
  have lo := h.1
  have hi := h.2.1
  refine ⟨by omega, ?_,?_⟩
  · rw [radix_add]
    change b+4*x < radix e*4
    omega
  · intro j hj
    cases j with
    | zero =>
      simp only [radix,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left,nonzeroDigit]
      omega
    | succ j =>
      have hd := h.2.2 j (by omega)
      rw [radix_add,Int.mul_comm (radix j),←Int.ediv_ediv_of_nonneg (radix_pos 1).le]
      change ((b+4*x)/4/radix j)%4 = 0 ∨ ((b+4*x)/4/radix j)%4 = nonzeroDigit .a
      have eq : (b+4*x)/4=x := by omega
      simpa only [eq] using hd

/-- Existence of the carry-free split, with the same low-word encoding used
in the definitions of A and B. The range includes all words of length zero. -/
theorem digit_split (e : ℕ) (r : ℕ) (hr : r < 4^e) :
    ∃ a b : ℕ, Word .a e a ∧ Word .a e b ∧ a+2*b=r := by
  induction e generalizing r with
  | zero =>
    have hr0 : r=0 := by simpa using hr
    have hw : Word .a 0 0 := ⟨le_rfl,radix_pos _,by simp⟩
    exact ⟨0,0,hw,hw,by omega⟩
  | succ e ih =>
    rw [pow_succ] at hr
    obtain ⟨a,b,ha,hb,he⟩ := ih (r/4) ((Nat.div_lt_iff_lt_mul (by decide)).2 hr)
    let u := r%2
    let v := r%4/2
    have hu : u=0 ∨ u=1 := by dsimp [u]; omega
    have hv : v=0 ∨ v=1 := by dsimp [v]; omega
    refine ⟨u+4*a,v+4*b,?_,?_,?_⟩
    · push_cast; exact prepend ha (by exact_mod_cast hu)
    · push_cast; exact prepend hb (by exact_mod_cast hv)
    · dsimp [u,v]; omega

end Erdos1145.Construction
