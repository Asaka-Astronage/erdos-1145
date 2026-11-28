module

public import NearbyActual
public import JumpCount

@[expose] public section

namespace Erdos1145.Construction

open NearbyWidth

def localBound := 168 * (((100*paperC+1)*3)*(4*paperC)).toNat

noncomputable def nearPairs (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (pairs A B n).filter fun ab => ∃ a b : Code,
    (val false a,val true b)=ab ∧ 2*(max a.i b.i-min a.i b.i) ≤ width (max a.i b.i)

noncomputable def farPairs (n : ℕ) := pairs A B n \ nearPairs n

private noncomputable def exceptional (n j : ℕ) (s : Bool) : Finset (ℕ × ℕ) :=
  if first ≤ j-1 ∧ width ((j-1)+1)=width (j-1)+2 then adjacentPairs (j-1) n s else ∅

private theorem exceptional_count (n j : ℕ) (s : Bool) : (exceptional n j s).card ≤ 10*C := by
  unfold exceptional
  split
  · rename_i h; exact jump_count h.1 h.2 s
  · simp

private noncomputable def oneSide (n j : ℕ) (s : Bool) :=
  nearbyPairs n j (width j) s ∪ nearbyPairs n j (width j-2) s ∪ exceptional n j s

private theorem side_count (n j : ℕ) (s : Bool) : (oneSide n j s).card ≤ 2*localBound+10*C := by
  unfold oneSide
  have h := Finset.card_union_le (nearbyPairs n j (width j) s) (nearbyPairs n j (width j-2) s)
  have h' := Finset.card_union_le (nearbyPairs n j (width j) s ∪ nearbyPairs n j (width j-2) s)
    (exceptional n j s)
  have h₁ : _ ≤ localBound := nearby_count n j (width j) s
  have h₂ : _ ≤ localBound := nearby_count n j (width j-2) s
  have he := exceptional_count n j s
  omega

private theorem side_mem {n : ℕ} {ab : ℕ × ℕ} (hab : ab ∈ pairs A B n) (s : Bool) (sm lg : Code)
    (hil : sm.i ≤ lg.i) (near : 2*(lg.i-sm.i) ≤ width lg.i)
    (hsm : val s sm = if s then ab.2 else ab.1)
    (hlg : val (!s) lg = if s then ab.1 else ab.2) : ab ∈ oneSide n lg.i s := by
  classical
  obtain ⟨_,_,sum⟩ := mem_pairs.mp hab
  rcases nearby_scales sm.active hil near with ⟨adj,jump⟩|⟨hlen,_,_⟩
  · apply Finset.mem_union_right
    have he : lg.i-1=sm.i := by omega
    have hei : first ≤ lg.i-1 ∧ width (lg.i-1+1)=width (lg.i-1)+2 := by
      rw [he]; exact ⟨sm.active,adj ▸ jump⟩
    unfold exceptional
    rw [ite_eq_left hei,he]
    apply Finset.mem_filter.mpr
    let r : AdjacentPair sm.i n s := ⟨sm,lg,rfl,adj,by rw [hsm,hlg]; cases s <;> simp_all [add_comm]⟩
    exact ⟨hab,⟨r,by cases s <;> apply Prod.ext <;> first | exact hsm | exact hlg⟩⟩
  · apply Finset.mem_union_left
    have good {w : ℕ} (hw : width sm.i=w) : ab ∈ nearbyPairs n lg.i w s := by
      exact Finset.mem_filter.mpr ⟨hab,sm,lg,rfl,hil,near,hlen,hw,hsm,hlg⟩
    rcases nearby_width sm.active hil near with h|h
    · exact Finset.mem_union_left _ (good h.symm)
    · exact Finset.mem_union_right _ (good (by omega))

/-- Global bound on all nearby pairs. The block index, both orientations,
width ratio, jump exception and all possible lengths have been summed. -/
theorem near_count (n : ℕ) : (nearPairs n).card ≤ 8*localBound+40*C := by
  classical
  obtain ⟨k,hk⟩ := larger_block_window n
  let both (j : ℕ) := oneSide n j false ∪ oneSide n j true
  have sub : nearPairs n ⊆ both k ∪ both (k+1) := by
    intro ab h
    obtain ⟨hp,a,b,eq,hn⟩ := Finset.mem_filter.mp h
    subst ab
    have sum := (mem_pairs.mp hp).2.2
    have idx := hk a b sum
    have hm : (val false a,val true b) ∈ both (max a.i b.i) := by
      by_cases hi : a.i ≤ b.i
      · rw [max_eq_right hi,min_eq_left hi] at hn
        rw [max_eq_right hi]; exact Finset.mem_union_left _ (side_mem hp false a b hi hn rfl rfl)
      · have ht := le_of_not_ge hi
        rw [max_eq_left ht,min_eq_right ht] at hn
        rw [max_eq_left ht]; exact Finset.mem_union_right _ (side_mem hp true b a ht hn rfl rfl)
    rcases idx with h|h
    · exact Finset.mem_union_left _ (h ▸ hm)
    · exact Finset.mem_union_right _ (h ▸ hm)
  have count (j : ℕ) : (both j).card ≤ 2*(2*localBound+10*C) := by
    have := Finset.card_union_le (oneSide n j false) (oneSide n j true)
    have := side_count n j false; have := side_count n j true
    unfold both; omega
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have := count k; have := count (k+1); omega

/-- For every representation counted in the remaining finset, every choice
of codes is in the strict far regime of §5. -/
theorem far_of_mem {n : ℕ} {a b : Code} (h : (val false a,val true b) ∈ farPairs n) :
    width (max a.i b.i) < 2*(max a.i b.i-min a.i b.i) := by
  classical
  obtain ⟨hab,hn⟩ := Finset.mem_sdiff.mp h
  by_contra! hnear
  exact hn (Finset.mem_filter.mpr ⟨hab,⟨a,b,rfl,hnear⟩⟩)

/-- The representation function splits exactly into the two disjoint cases. -/
theorem representation_count_split (n : ℕ) :
    (pairs A B n).card = (nearPairs n).card + (farPairs n).card := by
  classical
  have hs : nearPairs n ⊆ pairs A B n := Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card hs
  unfold farPairs
  omega

theorem bounded_of_far (M : ℕ) (h : ∀ n, (farPairs n).card ≤ M) :
    ∀ n, (pairs A B n).card ≤ 8*localBound+40*C+M := by
  intro n
  rw [representation_count_split]
  exact Nat.add_le_add (near_count n) (h n)

end Erdos1145.Construction
