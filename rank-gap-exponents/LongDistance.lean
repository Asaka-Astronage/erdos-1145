import Distance
import ReadCoordinates

noncomputable section
open Finset
namespace BoundedRank.Calendar.Parameters
open Schedule
variable (p : Parameters)

def sideAt (s : Side) (x : Birth) (y : ℕ) := s.coord (p.D x y) (p.E x y)
theorem sideAt_pos (s : Side) (x : Birth) (y : ℕ) : 0 < p.sideAt s x y := by
  cases s; exact p.D_pos ..; exact p.E_pos ..
theorem sideAt_height (s : Side) (x : Birth) (y : ℕ) :
    (y:ℝ) ≤ p.height (p.sideAt s x y) ∧ p.height (p.sideAt s x y) ≤ y+1 := by
  cases s; exact p.height_D ..; exact p.height_E ..
theorem side_eq (s : Side) (k : ℕ) : p.schedule.factorMod k s =
    ∏ x ∈ p.naked (p.index k), p.sideAt s x (p.atWeight k x) := by cases s <;> rfl
theorem factor_pos (s : Side) (k : ℕ) : 0 < p.schedule.factorMod k s := by
  cases s; exact p.d_pos _; exact p.e_pos _
theorem pure_pos (s : Side) (k : ℕ) : 0 < p.schedule.pureMod k s := by
  cases s; exact p.two_pos _; exact p.q_pos _
theorem read_pos (s : Side) (k w : ℕ) : 0 < p.readMod k w s := by
  apply prod_pos
  intro x _
  exact p.sideAt_pos s x _
theorem mass_mono {I J : Finset Birth} (h : I ⊆ J) : p.mass I ≤ p.mass J :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem lost_mass (k w : ℕ) :
    p.mass (p.naked (p.absoluteIndex w)) ≤ p.mass (p.readSet k w) +
    2*(p.T+1)*(p.clock.step (p.absoluteIndex w)+p.clock.time (p.index k-p.period)) := by
  let a := p.absoluteIndex w
  let I := p.naked a
  let U := p.readSet k w
  let A : Finset Birth := {a-p.period} ×ˢ univ
  let B : Finset Birth := Ico 0 (p.index k-p.period) ×ˢ univ
  have sub : I \ U ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hi,nu⟩ := mem_sdiff.mp hx
    change x ∉ p.readSet k w at nu
    by_cases eq : x.1=a-p.period
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr eq,mem_univ _⟩)
    · apply mem_union_right
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by
        by_contra! h
        exact nu (mem_filter.mpr ⟨hi,eq,h⟩)⟩,mem_univ _⟩
  have hA : p.mass A ≤ 2*((p.T+1)*p.clock.step a) := by
    simp only [A,mass,sum_product,sum_const,card_univ,Fintype.card_bool,smul_eq_mul,sum_singleton,weight]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (p.clock.step_mono (Nat.sub_le ..)))
  have hB : p.mass B ≤ 2*((p.T+1)*p.clock.time (p.index k-p.period)) := by
    simp only [B,mass,sum_product,sum_const,card_univ,Fintype.card_bool,smul_eq_mul,←mul_sum]
    rw [p.weight_Ico (Nat.zero_le _)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hab : p.mass (A∪B) ≤ p.mass A + p.mass B := by
    have he : p.mass (A∪B)+p.mass (A∩B) = p.mass A+p.mass B := sum_union_inter
    omega
  have hl := ((p.mass_mono sub).trans hab).trans (Nat.add_le_add hA hB)
  have he : p.mass (I \ U)+p.mass U=p.mass I := sum_sdiff (filter_subset ..)
  change p.mass I ≤ p.mass U+2*(p.T+1)*(p.clock.step a+p.clock.time (p.index k-p.period))
  nlinarith only [he,hl]

theorem read_mass_lower (k w : ℕ) (s : Side) :
    (p.mass (p.readSet k w):ℝ) ≤ p.height (p.readMod k w s) := by
  rw [readMod,p.height_prod _ (fun x => p.coord x s) (fun x _ => p.sideAt_pos s x (p.weight x.1))]
  simp only [mass,Nat.cast_sum]
  exact sum_le_sum (fun x _ => (p.sideAt_height s x _).1)

theorem extra_bounds (j : ℕ) (s : Side) :
    (p.mass (p.naked (p.index j)):ℝ) ≤ p.height (p.schedule.factorMod j s) ∧
    p.height (p.schedule.factorMod j s) ≤ p.mass (p.naked (p.index j)) +
      2*((p.T:ℝ)+1)*p.clock.step (p.index j) + 2*p.period := by
  let I := p.naked (p.index j)
  have c := p.height_coord_prod j I _ (p.sideAt_height s) (p.sideAt_pos s)
  have ch := p.mass_change j I
  have card : I.card ≤ 2*p.period := (card_le_card (sdiff_subset : I ⊆ _)).trans (p.window_card _)
  rw [p.side_eq]
  refine ⟨(Nat.cast_le.mpr ch.1).trans c.1,c.2.trans (add_le_add ?_ (by exact_mod_cast card))⟩
  exact_mod_cast (by simpa only [weight,←Nat.mul_assoc] using ch.2 :
    p.actualMass j I ≤ p.mass I+2*(p.T+1)*p.clock.step (p.index j))

theorem waiting_gap {k w : ℕ} (h : p.absoluteIndex w+p.waitAge ≤ p.index k) :
    p.now (p.endStage w)+(p.waitAge-1)*p.clock.step (p.absoluteIndex w) ≤ p.now k := by
  let a := p.absoluteIndex w
  have hw : 1 ≤ p.waitAge := by unfold waitAge; have := p.T_pos; omega
  have hle : a+1 ≤ a+p.waitAge := by omega
  have sum := p.clock.mass_Ico hle
  have bound := sum_le_sum (s := Ico (a+1) (a+p.waitAge)) (f := fun _ => p.clock.step a)
    (g := p.clock.step) (fun j hj => p.clock.step_mono (by have := (mem_Ico.mp hj).1; omega))
  simp only [sum_const,Nat.card_Ico,smul_eq_mul] at bound
  rw [show a+p.waitAge-(a+1)=p.waitAge-1 by omega] at bound
  have cap := (p.clock.time_strict.monotone h).trans (p.index_lo k)
  have endt := p.last_time w
  change p.now (p.endStage w)+1=p.clock.time (a+1) at endt
  change p.clock.time (a+p.waitAge) ≤ p.now k at cap
  change p.now (p.endStage w)+(p.waitAge-1)*p.clock.step a ≤ p.now k
  omega

theorem read_missing {k w : ℕ} (hn : p.index k-p.gridAge ≤ p.absoluteIndex w) (s : Side) :
    p.height (p.schedule.factorMod (p.endStage w) s) ≤ p.height (p.readMod k w s) +
      6*((p.T:ℝ)+1)*p.clock.step (p.absoluteIndex w) + 2*p.period := by
  have h := (p.extra_bounds (p.endStage w) s).2
  rw [p.end_index] at h
  have hh := (p.stale_time (p.period_le_index k)).trans (p.clock.step_mono hn)
  have h' : (p.mass (p.naked (p.absoluteIndex w)):ℝ) ≤ p.mass (p.readSet k w) +
      2*((p.T:ℝ)+1)*(p.clock.step (p.absoluteIndex w)+ (p.clock.time (p.index k-p.period):ℝ)) := by
    exact_mod_cast p.lost_mass k w
  have h₁ := p.read_mass_lower k w s
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh)
    (by positivity : (0:ℝ) ≤ 2*((p.T:ℝ)+1))
  linarith

theorem other_spread (w : ℕ) (s : Side) :
    p.height (p.schedule.anchorMod (p.endStage w) s) ≤
      p.height (p.schedule.anchorMod (p.firstStage w) s) +
      (2*((p.T:ℝ)+1)+1)*p.clock.step (p.absoluteIndex w) + 2*p.period + 4 := by
  let d := p.endStage w
  let l := p.firstStage w
  have h₁ := (p.extra_bounds d s).2
  have h₂ := (p.extra_bounds l s).1
  rw [show p.index d=p.absoluteIndex w from p.end_index _] at h₁
  rw [show p.index l=p.absoluteIndex w from p.first_index _] at h₂
  have t₁ := (p.pure_height d s).2
  have t₂ := (p.pure_height l s).1
  have ht := p.last_time w
  rw [p.clock.time_succ,←p.first_time] at ht
  have hz : (p.now d:ℝ) ≤ p.now l + (p.clock.step (p.absoluteIndex w):ℝ) := by
    exact_mod_cast (by omega : p.now (p.endStage w) ≤ p.now (p.firstStage w)+p.clock.step (p.absoluteIndex w))
  change p.height (p.schedule.anchorMod d s) ≤ p.height (p.schedule.anchorMod l s) + (2*((p.T:ℝ)+1)+1)*p.clock.step (p.absoluteIndex w)+2*p.period+4
  rw [p.schedule.anchorMod_eq,p.schedule.anchorMod_eq,p.height_mul (p.factor_pos ..) (p.pure_pos ..),
    p.height_mul (p.factor_pos ..) (p.pure_pos ..)]
  linarith

def separatingMod (k w : ℕ) (s : Side) := p.data.modulus w * p.readMod k w s *
    p.schedule.pureMod k s * p.schedule.anchorMod (p.firstStage w) s.other

theorem separation_long {k w : ℕ} (near : p.index k-p.gridAge ≤ p.absoluteIndex w)
    (long : p.absoluteIndex w+p.waitAge ≤ p.index k) (s : Side) :
    12*(p.data.L+5)*p.data.X (p.endStage w) < p.separatingMod k w s := by
  let d := p.endStage w
  let l := p.firstStage w
  let δ := p.clock.step (p.absoluteIndex w)
  have eq : p.data.X d = p.data.modulus w * p.schedule.factorMod d s * p.schedule.pureMod d s *
      p.schedule.anchorMod d s.other := by
    have em : p.data.M d = p.data.modulus w := congrArg p.data.modulus (p.block_last w)
    rw [←em]
    cases s
    · change p.data.M d * ((p.d d*p.twoPower d)*(p.e d*p.q d)) = p.data.M d*p.d d*p.twoPower d*(p.e d*p.q d)
      ring
    · change p.data.M d * ((p.d d*p.twoPower d)*(p.e d*p.q d)) = p.data.M d*p.e d*p.q d*(p.d d*p.twoPower d)
      ring
  have mpos : 0 < p.data.modulus w := p.schedule.modulus_pos w
  have rpos := p.read_pos s k w
  have spos : 0 < p.separatingMod k w s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos mpos rpos) (p.pure_pos ..)) (p.anchor_pos ..)
  apply (p.height_lt_iff (Nat.mul_pos (by omega) (p.X_pos _)) spos).mp
  change p.height (12*(p.data.L+5)*p.data.X d) < p.height (p.data.modulus w*p.readMod k w s*
    p.schedule.pureMod k s*p.schedule.anchorMod l s.other)
  rw [p.height_mul (by omega) (p.X_pos _),eq]
  have log4 (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
      p.height (a*b*c*d) = p.height a + p.height b + p.height c + p.height d := by
    rw [p.height_mul (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd,
      p.height_mul (Nat.mul_pos ha hb) hc,p.height_mul ha hb]
  rw [log4 _ _ _ _ mpos (p.factor_pos s d) (p.pure_pos s d) (p.anchor_pos d s.other),
    log4 _ _ _ _ mpos rpos (p.pure_pos s k) (p.anchor_pos l s.other)]
  have lost := p.read_missing near s
  have spread := p.other_spread w s.other
  have head := (p.pure_height k s).1
  have tail := (p.pure_height d s).2
  have gap := p.waiting_gap long
  have hW : p.waitAge-1+1=p.waitAge := by have := p.T_pos; unfold waitAge; omega
  have eqw : ((p.waitAge-1:ℕ):ℝ) = 1000*(p.T:ℝ)-1 := by
    have hh : ((p.waitAge-1:ℕ):ℝ)+1=1000*(p.T:ℝ) := by exact_mod_cast hW
    linarith
  have gapR : (p.now d:ℝ)+((p.waitAge-1:ℕ):ℝ)*δ ≤ p.now k := by exact_mod_cast gap
  rw [eqw] at gapR
  have seed := p.seed_budget (p.absoluteIndex w)
  have hβ : p.height (12*(p.data.L+5)) ≤ δ :=
    (p.height_le_self (by omega)).trans (Nat.cast_le.mpr (by dsimp [δ]; omega))
  have hm : (p.period:ℝ) ≤ δ := by exact_mod_cast (by dsimp [δ]; omega : p.period ≤ δ)
  have hd : (1:ℝ) ≤ δ := by exact_mod_cast p.clock.step_pos _
  have ht : (1024:ℝ) ≤ p.T := by exact_mod_cast p.T_large
  change p.height (p.schedule.factorMod d s) ≤ _ + 6*((p.T:ℝ)+1)*δ + _ at lost
  change p.height (p.schedule.anchorMod d s.other) ≤ p.height (p.schedule.anchorMod l s.other) +
    (2*((p.T:ℝ)+1)+1)*δ + _ + _ at spread
  nlinarith only [lost,spread,head,tail,gapR,hβ,hm,hd,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg δ)]

end BoundedRank.Calendar.Parameters
