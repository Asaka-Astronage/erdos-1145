module

public import Adjacent

@[expose] public section

namespace Erdos1145.Construction

open NearbyWidth Adjacent

theorem width_succ {i : ℕ} (hi : first ≤ i) :
    width (i+1)=width i ∨ width (i+1)=width i+2 := by
  have hmono : i.sqrt ≤ (i+1).sqrt := Nat.sqrt_le_sqrt (Nat.le_succ i)
  have hlt := Nat.lt_succ_sqrt i
  have hle : (i+1).sqrt < i.sqrt+2 := Nat.sqrt_lt'.2 (by nlinarith)
  have hmin := (width_spec hi).1
  unfold width at *
  omega

theorem word_pad {side : Side} {k n : ℕ} {x : ℤ} (h : Word side k x) (hk : k ≤ n) : Word side n x := by
  have inc {f g : ℕ} (hle : f ≤ g) : radix f ≤ radix g :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 4) hle
  refine ⟨h.1,lt_of_lt_of_le h.2.1 (inc hk),?_⟩
  intro i _
  by_cases hi : i < k
  · exact h.2.2 i hi
  · have hx := lt_of_lt_of_le h.2.1 (inc (show k ≤ i by omega))
    exact Or.inl (by rw [Int.ediv_eq_zero_of_lt h.1 hx]; decide)

private theorem shapes {i : ℕ} (hi : first ≤ i) :
    ∃ (j : Bool) (k : ℕ), k ≤ e i ∧ k ≤ e (i+1) ∧ m (i+1)=S j*m i ∧
      P i = 4^k*S j ∧ P (i+1) = 4^k*L j := by
  have hw := (width_spec hi).2.1.trans (Nat.sqrt_le_self _)
  have hw' := (width_spec (i:=i+1) (by omega : first ≤ i+1)).2.1.trans (Nat.sqrt_le_self _)
  rcases width_succ hi with h|h
  · have eq : e (i+1)=e i+1 := by unfold e; omega
    refine ⟨false,e i,le_rfl,by omega,?_,?_,?_⟩ <;> simp [P,m,h,eq,S,L,pow_succ]
  · have eq : e i=e (i+1)+1 := by unfold e; omega
    refine ⟨true,e (i+1),by omega,le_rfl,?_,?_,?_⟩
    · simp [m,h,S,pow_add,Nat.mul_comm]
    · simp [P,eq,S,pow_succ]
    · simp [P,L]

/-- All integers in the adjacent-block interval, including width jumps. -/
theorem adjacent_block_coverage {i n : ℕ} (hi : first ≤ i)
    (lo : 21*start i ≤ 4*n) (up : 2*n ≤ 21*start i) :
    ∃ a ∈ A, ∃ b ∈ B, a+b=n := by
  obtain ⟨j,k,hk,hk',hm,hp,hp'⟩ := shapes hi
  let unit := 4^k
  let H := n/unit
  let r := n%unit
  have pos : 0 < unit := pow_pos (by decide : 0 < (4:ℕ)) _
  have hr : r < unit := Nat.mod_lt _ pos
  have hsum : r+unit*H=n := Nat.mod_add_div ..
  have st : start i=unit*(C*S j*m i*m i) := by unfold start; rw [←scale hi,hp]; dsimp [unit]; ring
  rw [st] at lo up
  have hlo : 21*(C*S j*m i*m i) ≤ 4*(H+1) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [lo,hsum,hr]
  have hup : 2*H ≤ 21*(C*S j*m i*m i) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [up,hsum,Nat.zero_le r]
  obtain ⟨a,b,ha,hb,h⟩ := high hi j (H:=H)
    (by have h' : (21:ℤ)*(C*S j*m i*m i:ℕ) ≤ 4*((H:ℤ)+1) := by exact_mod_cast hlo
        push_cast at h'; linarith)
    (by have h' : 2*(H:ℤ) ≤ 21*(C*S j*m i*m i:ℕ) := by exact_mod_cast hup
        push_cast at h'; linarith)
  obtain ⟨d,f,hd,hf,hef⟩ := digit_split k r hr
  let ca : Code := ⟨i,a,d,hi,ha,word_pad hd hk⟩
  let cb : Code := ⟨i+1,b,f,by omega,hm ▸ hb,word_pad hf hk'⟩
  refine ⟨val false ca,⟨ca,rfl⟩,val true cb,⟨cb,rfl⟩,?_⟩
  change P i*coeff (m i) a false+1*d+(P (i+1)*coeff (m (i+1)) b true+2*f)=n
  rw [hp,hp',hm]
  rw [←h,←hef] at hsum
  change d+2*f+4^k*(S j*coeff (m i) a false+L j*coeff (S j*m i) b true)=n at hsum
  linarith only [hsum]

/-- The manuscript's exact eventual-coverage threshold, for the concrete A and B. -/
theorem eventual_coverage {n : ℕ} (hn : 5*start first ≤ 2*n) :
    ∃ a ∈ A, ∃ b ∈ B, a+b=n := by
  have unbounded : ∃ k, 2*n < 5*start k := by
    refine ⟨2*n+1,?_⟩
    have hpow : 2*n+1 < 2^(2*n+1) := Nat.lt_two_pow_self
    have hp := Nat.pow_le_pow_left (by decide : 2 ≤ 4) (2*n+1)
    have hc := Nat.mul_le_mul_right (4^(2*n+1)) (by decide : 1 ≤ C)
    unfold start
    omega
  let k := Nat.find unbounded
  have hk : 2*n < 5*start k := Nat.find_spec unbounded
  have mono {a b : ℕ} (h : a ≤ b) : start a ≤ start b :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) h)
  have hfirst : first < k := by
    by_contra! h
    have := mono h
    omega
  let i := k-1
  have hsucc : i+1=k := by dsimp [i]; omega
  have hl : 5*start i ≤ 2*n := by
    have := Nat.find_min unbounded (show i < k by omega)
    omega
  have st : start k=4*start i := by rw [←hsucc]; unfold start; rw [pow_succ]; ring
  rw [st] at hk
  by_cases h : 2*n ≤ 11*start i
  · exact same_block_coverage (by omega) hl h
  · exact adjacent_block_coverage (i:=i) (n:=n) (by omega) (by omega) (by omega)

end Erdos1145.Construction
