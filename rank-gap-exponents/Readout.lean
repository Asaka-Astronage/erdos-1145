import Representations
import ProductBasis

open Finset
namespace BoundedRank
namespace Side
def project {R : ℕ} (F : Factor R) : (s : Side) → ZMod F.N →+* ZMod (s.coord F.D F.E)
  | .a => (RingHom.fst _ _).comp (ZMod.chineseRemainder F.cop).toRingHom
  | .b => (RingHom.snd _ _).comp (ZMod.chineseRemainder F.cop).toRingHom
end Side

theorem count_thin {α : Type*} (T : Finset α) {R : ℕ} (F : Factor R) (s : Side) (G : ℕ) (f : α → ℕ) {b : ℕ}
    (hs : ∀ x ∈ T, Shifted F.basis G (f x)) (hf : OneResidue T f (s.coord F.D F.E))
    (bound : ∀ U ⊆ T, OneResidue U f F.N → U.card ≤ b) : T.card ≤ 3*fiberBound R*b := by
  classical
  by_cases ne : T.Nonempty
  · obtain ⟨x₀,h₀⟩ := ne
    let d := s.coord F.D F.E
    let π := Side.project F s
    have thin (z : ZMod d) : (fiber F.basis π z).card ≤ fiberBound R := by
      cases s
      · exact F.basis_spec.2.1 _
      · exact F.basis_spec.2.2 _
    have h := count_cert T (univ : Finset (Fin 3)) (fun x i => (f x:ZMod F.N)-shift G i ∈ F.basis)
      (b := fiberBound R*b) (fun x hx => by obtain ⟨i,hi⟩ := hs x hx; exact ⟨i,mem_univ _,hi⟩) (by
        intro i _ U sub hu
        let I := fiber F.basis π ((f x₀:ZMod d)-shift G i)
        have hr := count_cert U I (fun x g => (f x:ZMod F.N)-shift G i = g) (b := b) (by
          intro x hx
          refine ⟨_,mem_fiber.mpr ⟨hu x hx,?_⟩,rfl⟩
          rw [map_sub,map_natCast,map_shift]
          exact congrArg (fun a : ZMod d => a - shift G i) (hf.cast x (sub hx) x₀ h₀)) (by
          intro g _ V sub' eq
          apply bound _ (sub'.trans sub)
          intro x hx y hy
          exact (ZMod.natCast_eq_natCast_iff ..).mp (sub_left_inj.mp ((eq x hx).trans (eq y hy).symm)))
        exact hr.trans (Nat.mul_le_mul_right _ (thin _)))
    simpa [Nat.mul_assoc] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]


namespace Side
theorem coord_dvd {a b c d : ℕ} (s : Side) (h : a ∣ c) (h' : b ∣ d) : s.coord a b ∣ s.coord c d := by
  cases s; exact h; exact h'
theorem coord_dvd_N (s : Side) {R : ℕ} (F : Factor R) : s.coord F.D F.E ∣ F.N := by
  cases s; exact dvd_mul_right ..; exact dvd_mul_left ..
@[simp] theorem coord_one (s : Side) : s.coord 1 1 = 1 := by cases s <;> rfl
end Side

namespace Schedule

/-- The projection of the interval basis to this completed factor is contained
in its fixed basis. The divisibility enables projection of shifted labels. -/
structure AuxiliaryAt {R : ℕ} (S : Schedule) (v : ℕ) (F : Factor R) : Prop where
  dvd : F.N ∣ S.modulus v
  project : ∀ x ∈ S.basis v, (x.val : ZMod F.N) ∈ F.basis

def BareAt {R : ℕ} (S : Schedule) (k : ℕ) (F : Factor R) : Prop :=
  F.D ∣ S.d k ∧ F.E ∣ S.e k

theorem auxiliary_shift {R : ℕ} {S : Schedule} {v : ℕ} {F : Factor R}
    (h : AuxiliaryAt S v F) {G z : ℕ} (hz : Shifted (S.basis v) G z) :
    Shifted F.basis G z := by
  let : NeZero (S.modulus v) := ⟨(S.modulus_pos v).ne'⟩
  obtain ⟨i,hi⟩ := hz
  let π := ZMod.castHom h.dvd (ZMod F.N)
  let x := (z : ZMod (S.modulus v)) - shift G i
  have pp : π x = (x.val : ZMod F.N) := by
    nth_rw 1 [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hh := h.project x hi
  rw [← pp] at hh
  exact ⟨i,by simpa only [x,map_sub,map_natCast,map_shift] using hh⟩

/-- Finite branching with a hereditary certificate. -/
def Branch {α : Type*} (T : Finset α) (P : Finset α → Prop) (c : ℕ) : Prop :=
  ∀ (b : ℕ), (∀ U ⊆ T, P U → U.card ≤ b) → T.card ≤ c*b

theorem branch_of_known {α : Type*} {T : Finset α} {P : Finset α → Prop} (h : P T) :
    Branch T P 1 := fun b bound => by simpa using bound T (by rfl) h

theorem Branch.weaken {α : Type*} {T : Finset α} {P Q : Finset α → Prop} {c d : ℕ}
    (h : Branch T P c) (cd : c ≤ d) (pq : ∀ U ⊆ T, P U → Q U) : Branch T Q d := by
  intro b bound
  exact (h b fun U sub hp => bound U sub (pq U sub hp)).trans (Nat.mul_le_mul_right _ cd)

theorem Branch.bind {α : Type*} {T : Finset α} {P Q : Finset α → Prop} {c d : ℕ}
    (h : Branch T P c) (next : ∀ U ⊆ T, P U → Branch U Q d) : Branch T Q (c*d) := by
  intro b bound
  rw [Nat.mul_assoc]
  exact h _ fun U sub hp => next U sub hp b fun V sub' hq => bound V (sub'.trans sub) hq

/-- A product of pairwise coprime coordinates can be read successively. -/
theorem branch_product {α ι : Type*} {f : α → ℕ} (T : Finset α) (I : Finset ι)
    (a c : ι → ℕ) (cop : (I : Set ι).Pairwise fun i j => (a i).Coprime (a j))
    (step : ∀ i ∈ I, ∀ U ⊆ T, Branch U (fun V => OneResidue V f (a i)) (c i)) :
    Branch T (fun V => OneResidue V f (∏ i ∈ I, a i)) (∏ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.prod_empty]
    exact branch_of_known (fun _ _ _ _ => by simp [Nat.ModEq,Nat.mod_one])
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    apply (step i (mem_insert_self ..) T (by rfl)).bind
    intro U sub hu
    apply (ih U (cop.mono (by simp)) (fun j hj V hv => step j (mem_insert_of_mem hj) V
      (hv.trans sub))).weaken le_rfl
    intro V hv h
    apply (hu.mono hv).combine h
    apply Nat.Coprime.prod_right
    intro j hj
    exact cop (by simp) (by simp [hj]) (by rintro rfl; exact hi hj)

theorem physical_label {α : Type*} (T : Finset α) (f : α → ℕ) (G : ℕ)
    {m : ℕ} (rem : OneResidue T f G) :
    OneResidue T (fun x => G * (f x/G)) m ↔ OneResidue T f m := by
  have eq (x : α) : G*(f x/G) + f x%G = f x := Nat.div_add_mod ..
  constructor
  · intro h x hx y hy
    rw [← eq x,← eq y]
    exact (h x hx y hy).add (congrArg (· % m) (rem x hx y hy))
  · intro h x hx y hy
    apply Nat.ModEq.add_right_cancel' (f x%G)
    conv_rhs => rw [show f x%G = f y%G from rem x hx y hy]
    simpa only [eq] using h x hx y hy

/-- Once the grid remainder is known, a thin projection reads the whole
physical residue, including the remainder. -/
theorem branch_thin {α : Type*} {R : ℕ} (T : Finset α) (F : Factor R) (s : Side)
    (G : ℕ) (f : α → ℕ) (rem : OneResidue T f G)
    (labels : ∀ x ∈ T, Shifted F.basis G (G*(f x/G)))
    (coord : OneResidue T f (s.coord F.D F.E)) :
    Branch T (fun U => OneResidue U f F.N) (3*fiberBound R) := by
  intro b bound
  apply count_thin T F s G (fun x => G*(f x/G)) labels ((physical_label T f G rem).mpr coord)
  intro U sub hu
  exact bound U sub ((physical_label U f G (rem.mono sub)).mp hu)

theorem branch_common {α : Type*} {R : ℕ} (T : Finset α) (F : Factor R)
    (Go Gn : ℕ) (fo fn : α → ℕ) (n : ℕ) (total : ∀ x ∈ T, fo x+fn x=n)
    (ro : OneResidue T fo Go) (rn : OneResidue T fn Gn)
    (oldC : ∀ x ∈ T, Shifted F.basis Go (Go*(fo x/Go)))
    (newC : ∀ x ∈ T, Shifted F.basis Gn (Gn*(fn x/Gn))) :
    Branch T (fun U => OneResidue U fo F.N) (9*pairBound R) := by
  intro b bound
  by_cases ne : T.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨y,hy⟩ := ne
  apply count_common T F.basis Go Gn (fun x => Go*(fo x/Go)) (fun x => Gn*(fn x/Gn))
    ((Go*(fo y/Go) + Gn*(fn y/Gn) : ℕ) : ZMod F.N) oldC newC
  · intro x hx
    have eq : Go*(fo x/Go) + Gn*(fn x/Gn) = Go*(fo y/Go) + Gn*(fn y/Gn) := by
      have e₁ : fo x%Go=fo y%Go := ro x hx y hy
      have e₂ : fn x%Gn=fn y%Gn := rn x hx y hy
      have a := Nat.div_add_mod (fo x) Go
      have b' := Nat.div_add_mod (fo y) Go
      have c := Nat.div_add_mod (fn x) Gn
      have d := Nat.div_add_mod (fn y) Gn
      have := total x hx
      have := total y hy
      omega
    rw [← Nat.cast_add,eq]
  · exact fun z => (F.basis_spec.1 z).2
  · exact fun U sub hu _ => bound U sub ((physical_label U fo Go (ro.mono sub)).mp hu)

end Schedule
end BoundedRank
