import StatementEps
import FiniteBasis

open Finset
namespace BoundedRank

structure Factor (ratio : ℕ) where
  D : ℕ
  E : ℕ
  cop : D.Coprime E
  loD : 16 ≤ D
  loE : 16 ≤ E
  hiD : D ≤ ratio*E
  hiE : E ≤ ratio*D

namespace Factor
variable {R : ℕ}
def N (F : Factor R) := F.D * F.E
theorem pos (F : Factor R) : 0 < F.N :=
  Nat.mul_pos (by have := F.loD; omega) (by have := F.loE; omega)
instance (F : Factor R) : NeZero F.N := ⟨F.pos.ne'⟩
noncomputable def basis (F : Factor R) : Finset (ZMod F.N) :=
  (finite_auxiliary_basis R F.D F.E F.cop F.loD F.loE F.hiD F.hiE).choose
theorem basis_spec (F : Factor R) : IsAuxiliaryBasis F.cop F.basis (pairBound R) (fiberBound R) :=
  (finite_auxiliary_basis R F.D F.E F.cop F.loD F.loE F.hiD F.hiE).choose_spec
end Factor

namespace ProductBasis
variable {ι : Type*} [Fintype ι] {R : ℕ} (f : ι → Factor R)
abbrev M := ∏ i, (f i).N
theorem pos : 0 < M f := Finset.prod_pos (fun i _ => (f i).pos)
instance : NeZero (M f) := ⟨(pos f).ne'⟩

/-- An auxiliary label is allowed exactly when all its projections are allowed. -/
noncomputable def C : Finset (ZMod (M f)) := by
  classical
  exact univ.filter fun x => ∀ i, (x.val : ZMod (f i).N) ∈ (f i).basis

theorem mem_C (x : ZMod (M f)) : x ∈ C f ↔ ∀ i, (x.val : ZMod (f i).N) ∈ (f i).basis := by
  classical
  simp [C]

theorem sum_spec (cop : Pairwise fun i j => (f i).N.Coprime (f j).N) (z : ZMod (M f)) :
    0 < (sumPairs (C f) z).card ∧ (sumPairs (C f) z).card ≤ pairBound R ^ Fintype.card ι := by
  classical
  let e := ZMod.prodEquivPi (fun i => (f i).N) cop
  have proj (x : ZMod (M f)) (i : ι) : e x i = (x.val : ZMod (f i).N) := by
    nth_rw 1 [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
    rfl
  let r : ZMod (M f) × ZMod (M f) ≃ ((i : ι) → ZMod (f i).N × ZMod (f i).N) :=
    (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  let I (i : ι) := sumPairs (f i).basis (e z i)
  have card : (sumPairs (C f) z).card = (Fintype.piFinset I).card := by
    apply card_equiv r
    rintro ⟨x,y⟩
    simp only [mem_sumPairs, mem_C, Fintype.mem_piFinset]
    change _ ↔ ∀ i, (e x i, e y i) ∈ I i
    simp only [I,mem_sumPairs]
    have eq : x+y=z ↔ ∀ i, e x i + e y i = e z i := by
      rw [← e.injective.eq_iff,map_add]
      exact funext_iff
    simp only [eq,proj,forall_and]
  rw [card,Fintype.card_piFinset]
  have h (i : ι) := (f i).basis_spec.1 (e z i)
  exact ⟨Finset.prod_pos (fun i _ => (h i).1),
    (Finset.prod_le_prod (fun i _ => (h i).2)).trans_eq (by simp)⟩

end ProductBasis
end BoundedRank
