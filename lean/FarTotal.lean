module

public import FarRecovery

@[expose] public section

namespace Erdos1145.Construction.Far

def Pair.point {n j s} (r : Pair n j s) : ℕ × ℕ :=
  if s then (val (!s) r.lg,val s r.sm) else (val s r.sm,val (!s) r.lg)

private theorem residue_eq {a b k : ℕ} (h : a%k=b%k) (hab : a<b+k) (hba : b<a+k) : a=b := by
  apply (show a ≡ b [MOD k] from h).eq_of_abs_lt
  rw [abs_lt]
  omega

private abbrev Label := Fin upperK × Fin 3 × Fin 64 × Fin foldK × Bool

private def encode {n j s} (a : Pair n j s) : Label :=
  (⟨a.lg.t%upperK,Nat.mod_lt _ (by dsimp [upperK]; omega)⟩,
   ⟨region a.sm.i j,by dsimp only [region]; split
                       · decide
                       · split <;> decide⟩,
   ⟨a.sm.i%64,Nat.mod_lt _ (by decide)⟩,
   ⟨band a%foldK,Nat.mod_lt _ (by dsimp [foldK]; omega)⟩,flag a)

private theorem same_point {n j s} (a b : Pair n j s) (h : encode a=encode b) : a.point=b.point := by
  have ht := residue_eq (congrArg (fun z : Label => z.1.val) h) (param_spread a b) (param_spread b a)
  have reg : region a.sm.i j=region b.sm.i j := congrArg (fun z : Label => z.2.1.val) h
  have hi := residue_eq (congrArg (fun z : Label => z.2.2.1.val) h)
    (index_spread a b ht reg) (index_spread b a ht.symm reg.symm)
  have hb := residue_eq (congrArg (fun z : Label => z.2.2.2.1.val) h)
    (band_spread a b ht hi) (band_spread b a ht.symm hi.symm)
  have hf : flag a=flag b := congrArg (fun z : Label => z.2.2.2.2) h
  have hs := recover_small a b ht hi hb hf
  have h₁ := a.sum; have h₂ := b.sum
  have hl : val (!s) a.lg=val (!s) b.lg := by omega
  unfold Pair.point
  rw [hs,hl]

noncomputable def atBlock (n j : ℕ) (s : Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (pairs A B n).filter (fun ab => ∃ r : Pair n j s, r.point=ab)

def blockBound := upperK*(3*(64*(foldK*2)))

private theorem bounded_by_label {α : Type*} (F : Finset α) (u v : ℕ)
    (f : ↥F → Fin u × Fin 3 × Fin 64 × Fin v × Bool) (inj : Function.Injective f) :
    F.card ≤ u*(3*(64*(v*2))) := by
  have h := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] using h

theorem block_count (n j : ℕ) (s : Bool) : (atBlock n j s).card ≤ blockBound := by
  classical
  let F := atBlock n j s
  have data (ab : ↥F) : ∃ r : Pair n j s, r.point=ab.val := (Finset.mem_filter.mp ab.property).2
  let f := fun ab : ↥F => encode (Classical.choose (data ab))
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (Classical.choose_spec (data a)).symm.trans
      ((same_point _ _ h).trans (Classical.choose_spec (data b)))
  exact bounded_by_label F upperK foldK f inj

theorem far_count (n : ℕ) : (farPairs n).card ≤ 4*blockBound := by
  classical
  obtain ⟨k,hk⟩ := larger_block_window n
  let both (j : ℕ) := atBlock n j false ∪ atBlock n j true
  have sub : farPairs n ⊆ both k ∪ both (k+1) := by
    intro ab h
    have hp := (Finset.mem_sdiff.mp h).1
    rcases ab with ⟨x,y⟩
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,hs⟩ := mem_pairs.mp hp
    have hd := far_of_mem h
    have z : (val false a,val true b) ∈ both (max a.i b.i) := by
      by_cases hi : a.i ≤ b.i
      · rw [max_eq_right hi,min_eq_left hi] at hd
        rw [max_eq_right hi]
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hp,⟨⟨a,b,rfl,hi,hd,hs⟩,rfl⟩⟩
      · have ht := le_of_not_ge hi
        rw [max_eq_left ht,min_eq_right ht] at hd
        rw [max_eq_left ht]
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hp,⟨⟨b,a,rfl,ht,hd,(Nat.add_comm ..).trans hs⟩,rfl⟩⟩
    rcases hk a b hs with eq|eq
    · exact Finset.mem_union_left _ (eq ▸ z)
    · exact Finset.mem_union_right _ (eq ▸ z)
  have bounds (j : ℕ) : (both j).card ≤ 2*blockBound := by
    have h := Finset.card_union_le (atBlock n j false) (atBlock n j true)
    have := block_count n j false; have := block_count n j true
    unfold both; omega
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have := bounds k; have := bounds (k+1); omega

end Erdos1145.Construction.Far
