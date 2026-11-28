module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Construction

@[expose] public section

namespace Erdos1145.Construction

open Filter Topology NearbyWidth

private theorem start_mono : Monotone start :=
  fun _ _ h => Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) h)

private theorem earlier_block {c d : Code} (h : c.i < d.i) (s : Bool) : val s c < val s d :=
  lt_of_lt_of_le (block_bounds s c).2 ((start_mono h).trans (block_bounds s d).1)

private theorem earlier_param {c d : Code} (hi : c.i = d.i) (ht : c.t < d.t) (s : Bool) :
    val s c < val s d := by
  have hv := m_four d.active
  have hs : 0 < (if s then m d.i+1 else m d.i-1) := by cases s <;> simp; omega
  have hl := low_lt s c
  rw [hi] at hl
  have hc : coeff (m d.i) c.t s < coeff (m d.i) d.t s := by
    unfold coeff
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ht hs) _
  have hle := Nat.mul_le_mul_left (P d.i) (show coeff (m d.i) c.t s+1 ≤ coeff (m d.i) d.t s from hc)
  rw [Nat.mul_add,Nat.mul_one] at hle
  unfold val
  rw [hi]
  omega

private theorem earlier_digit {c d : Code} (hi : c.i=d.i) (ht : c.t=d.t) (hd : c.d<d.d) (s : Bool) :
    val s c < val s d := by
  unfold val
  rw [hi,ht]
  cases s <;> simp <;> omega

private theorem earlier {c d : Code} (s u : Bool) (h : val s c < val s d) :
    val u c < val u d := by
  rcases lt_trichotomy c.i d.i with hi|hi|hi
  · exact earlier_block hi u
  · rcases lt_trichotomy c.t d.t with ht|ht|ht
    · exact earlier_param hi ht u
    · rcases lt_trichotomy c.d d.d with hd|hd|hd
      · exact earlier_digit hi ht hd u
      · simp [val,hi,ht,hd] at h
      · exact False.elim (lt_asymm h (earlier_digit hi.symm ht.symm hd s))
    · exact False.elim (lt_asymm h (earlier_param hi.symm ht s))
  · exact False.elim (lt_asymm h (earlier_block hi s))

private theorem code_exists (i : ℕ) (hi : first ≤ i) : ∃ c : Code, c.i = i := by
  obtain ⟨t,ht⟩ := exists_retained _ (m_min hi)
  have hz : Word .a (e i) 0 := ⟨le_rfl,radix_pos _,fun _ _ => Or.inl (by simp)⟩
  exact ⟨⟨i,t,0,hi,ht,hz⟩,rfl⟩

theorem range_infinite (s : Bool) : (Set.range (val s)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨c,hc⟩ := code_exists (first+n+1) (by omega)
  refine ⟨val s c,⟨c,rfl⟩,lt_of_lt_of_le ?_ (block_bounds s c).1⟩
  rw [hc]
  have hi : first+n+1 < 2^(first+n+1) := Nat.lt_two_pow_self
  have hp := Nat.pow_le_pow_left (by decide : 2 ≤ 4) (first+n+1)
  have hC : 1 ≤ C := by decide
  have hs := Nat.mul_le_mul_right (4^(first+n+1)) hC
  unfold start
  omega

theorem A_infinite : A.Infinite := range_infinite false
theorem B_infinite : B.Infinite := range_infinite true

private noncomputable def ranked (n : ℕ) : Code :=
  Classical.choose (Nat.nth_mem_of_infinite (p := (· ∈ A)) A_infinite n)

private theorem ranked_A (n : ℕ) : val false (ranked n) = Nat.nth (· ∈ A) n :=
  Classical.choose_spec (Nat.nth_mem_of_infinite (p := (· ∈ A)) A_infinite n)

private theorem ranked_B (n : ℕ) : val true (ranked n) = Nat.nth (· ∈ B) n := by
  let f := fun k => val true (ranked k)
  have hf : StrictMono f := by
    intro i j h
    apply earlier false true
    rw [ranked_A,ranked_A]
    exact Nat.nth_strictMono A_infinite h
  have hr : Set.range f = B := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨ranked j,rfl⟩
    · rintro ⟨c,rfl⟩
      obtain ⟨j,hj⟩ := Nat.subset_range_nth (p := (· ∈ A)) (show val false c ∈ A from ⟨c,rfl⟩)
      refine ⟨j,?_⟩
      have eq := (ranked_A j).trans hj
      apply le_antisymm <;> apply le_of_not_gt <;> intro h
      · exact (ne_of_gt (earlier true false h)) eq
      · exact (ne_of_lt (earlier true false h)) eq
  have hn := Nat.range_nth_of_infinite (p := (· ∈ B)) B_infinite
  have idf := (hf.range_inj_of_wellFoundedLT (Nat.nth_strictMono B_infinite)).mp (hr.trans hn.symm)
  exact congrFun idf n

/-- Uniform pointwise estimate before passing to the rank limit. -/
theorem relative_gap (c : Code) :
    val false c ≤ val true c ∧ m c.i * (val true c - val false c) ≤ 5 * val true c := by
  let v := m c.i
  let p := P c.i
  have hv : 4 ≤ v := m_four c.active
  have hs : v-1+1 = v := by omega
  have gap : val true c = val false c + (p*(2*c.t)+c.d) := by
    unfold val coeff
    change p*(C*v*v+(v+1)*c.t)+2*c.d = p*(C*v*v+(v-1)*c.t)+1*c.d+(p*(2*c.t)+c.d)
    rw [show v+1=(v-1)+2 by omega]
    ring
  have h₁ : v*(p*(2*c.t)) ≤ 4*(p*(C*v*v)) := by
    have ht : c.t ≤ 2*C*v := Nat.le_of_lt c.retained.1
    have := Nat.mul_le_mul_left (2*v*p) ht
    nlinarith only [this]
  have h₂ : v*c.d ≤ p*(C*v*v) := by
    have hd := low_lt false c
    change 1*c.d < p at hd
    have h := Nat.mul_le_mul_left v (show c.d ≤ p by omega)
    have hv' : 1 ≤ C*v := Nat.mul_pos (by decide : 0 < C) (by omega)
    have hh := Nat.mul_le_mul_left (p*v) hv'
    nlinarith only [h,hh]
  have base : p*(C*v*v) ≤ val true c := by
    have hh := (block_bounds true c).1
    have hsc : p*v*v=4^c.i := scale c.active
    unfold start at hh
    nlinarith only [hh,congrArg (C*·) hsc]
  constructor
  · omega
  · rw [gap, Nat.add_sub_cancel_left, ←gap]
    change v*(p*(2*c.t)+c.d) ≤ 5*val true c
    nlinarith only [h₁,h₂,base]

private theorem index_atTop : Tendsto (fun n => (ranked n).i) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (start (b+1))] with n hn
  have hval := (Nat.nth_strictMono A_infinite).id_le n
  change n ≤ Nat.nth (· ∈ A) n at hval
  rw [←ranked_A n] at hval
  by_contra! h
  have hbound := (block_bounds false (ranked n)).2
  have hmono := start_mono (show (ranked n).i+1 ≤ b+1 by omega)
  omega

private theorem parameter_atTop : Tendsto (fun n => m (ranked n).i) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [(tendsto_atTop.mp index_atTop) ((b+1)^2)] with n hn
  have h := Nat.le_sqrt'.2 hn
  have hw := (width_spec (ranked n).active).2.2
  have hpow : width (ranked n).i < 2^(width (ranked n).i) := Nat.lt_two_pow_self
  unfold m
  omega

/-- The manuscript's limit, for the actual two infinite sets and their
canonical increasing enumerations, indexed starting at zero. -/
theorem rank_ratio :
    Tendsto (fun n => (Nat.nth (· ∈ A) n : ℝ) / (Nat.nth (· ∈ B) n : ℝ)) atTop (𝓝 1) := by
  have hm : Tendsto (fun n => (m (ranked n).i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp parameter_atTop
  have hlim : Tendsto (fun n => 1 - 5/(m (ranked n).i : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hm.const_div_atTop (5:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
  all_goals
    intro n
    dsimp only
    rw [←ranked_A n,←ranked_B n]
    let c := ranked n
    have hpos : 0 < (val true c : ℝ) := by
      have hb := (block_bounds true c).1
      have hs : 0 < start c.i := Nat.mul_pos (by decide : 0 < C) (pow_pos (by decide) _)
      exact_mod_cast lt_of_lt_of_le hs hb
    have vpos : 0 < (m c.i : ℝ) := by exact_mod_cast (pow_pos (by decide : 0 < (2:ℕ)) (width c.i))
    obtain ⟨hle,hgap⟩ := relative_gap c
    have hl : (val false c : ℝ) ≤ val true c := by exact_mod_cast hle
    first
    | exact (div_le_one hpos).2 hl
    | have he : (m c.i : ℝ)*((val true c : ℝ)-val false c) ≤ 5*val true c := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast hgap
      change 1-5/(m c.i:ℝ) ≤ (val false c:ℝ)/val true c
      apply (le_div_iff₀ hpos).2
      field_simp [vpos.ne']
      nlinarith

end Erdos1145.Construction
