module

public import NearbyScales
public import NearbyCount
public import Representations

@[expose] public section

namespace Erdos1145.Construction

open NearbyWidth NearbyCount

private theorem double_word {k : ℕ} {x : ℤ} (hx : Word .a k x) : Word .b k (2*x) := by
  have h0 := hx.1
  have hr := word_bound hx
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  let r := radix i
  have low := wordLow hx hi.le
  have hsmall : 3*(x%r) < r := word_bound low
  have hpos : 0 < r := radix_pos _
  have hnon := Int.emod_nonneg x hpos.ne'
  have hxq := Int.emod_add_mul_ediv x r
  have eq : 2*x=2*(x%r)+r*(2*(x/r)) := by linarith
  have div : 2*x/r=2*(x/r) := by
    rw [eq,Int.add_mul_ediv_left _ _ hpos.ne',Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
  have hd := hx.2.2 i hi
  change x/r%4=0 ∨ x/r%4=1 at hd
  change 2*x/r%4=0 ∨ 2*x/r%4=2
  rw [div]
  omega

def kind (s : Bool) : Side := if s then .b else .a
def sg (s : Bool) : ℤ := if s then 1 else -1
def wordValue (s : Bool) (c : Code) : ℤ := (if s then 2 else 1)*(c.d:ℤ)

theorem valid_word (s : Bool) (c : Code) : Word (kind s) (e c.i) (wordValue s c) := by
  cases s with
  | false => simpa [kind,wordValue] using c.word
  | true => exact double_word c.word

theorem tag_ok (s : Bool) (c : Code) :
    Admissible 48 paperC ((paperC*(m c.i:ℤ)^2+(m c.i+sg s)*c.t)/((m c.i:ℤ)*m c.i)) := by
  have h1 := m_four c.active
  have hC : (C:ℤ)=paperC := by rfl
  cases s with
  | false =>
    convert! c.retained.2.1 using 2
    simp [tag,coeff,sg,hC,Nat.cast_sub (show 1 ≤ m c.i by omega),pow_two,mul_assoc,sub_eq_add_neg]
  | true =>
    convert! c.retained.2.2 using 2
    simp [tag,coeff,sg,hC,pow_two,mul_assoc]

theorem val_eq (s : Bool) (c : Code) : (val s c:ℤ)=
    radix (e c.i)*(paperC*(m c.i:ℤ)^2+(m c.i+sg s)*c.t)+wordValue s c := by
  have hv := m_four c.active
  have hC : (C:ℤ)=paperC := rfl
  cases s <;> simp [val,coeff,wordValue,sg,P,radix,hC,Nat.cast_sub (show 1 ≤ m c.i by omega),pow_two,mul_assoc,sub_eq_add_neg]

/-- Embed a concrete pair into the previously verified nearby count. The
image retains the numerical value of the larger-index summand. -/
private theorem embed (s : Bool) (small large : Code) (d : Context)
    (hn : (val s small : ℤ)+val (!s) large=d.n) (ht : d.top=e large.i)
    (hm : d.m=m small.i) (hmj : d.mj=m large.i) (hg : d.γ=sg s)
    (hs : d.side=kind (!s)) (hlen : e small.i ≤ e large.i)
    (hscale : ∃ D : ℕ, 0<D ∧ m small.i=4^(e large.i-e small.i)*D) :
    ∃ (L : ℕ) (r : Rep d L), radix d.top*(paperC*d.mj^2+(d.mj-d.γ)*r.s)+r.x=val (!s) large := by
  let L := e large.i-e small.i
  obtain ⟨D,hpos,hD⟩ := hscale
  have hfit : d.top-L=e small.i := by dsimp [L]; omega
  have hD' : d.m=radix L*D := by rw [hm]; unfold radix; exact_mod_cast hD
  have hscaleD : d.D L=(D:ℤ) := by
    unfold Context.D; rw [hD',Int.mul_ediv_cancel_left _ (radix_pos L).ne']
  have hsign : sg (!s) = -sg s := by cases s <;> decide
  have hop : Bridge.opposite d.side=kind s := by rw [hs]; cases s <;> rfl
  have hb := val_eq (!s) large
  have hg' : radix d.top*(paperC*d.mj^2+(d.mj-d.γ)*large.t)+wordValue (!s) large=val (!s) large := by
    rw [ht,hmj,hg,hb,hsign,sub_eq_add_neg]
  let r : Rep d L := {
    s := large.t, t := small.t, x := wordValue (!s) large, y := wordValue s small
    fit := by dsimp [L]; omega
    mScale := by rwa [hscaleD]
    dPos := by rw [hscaleD]; exact_mod_cast hpos
    tLower := by positivity
    tUpper := by rw [hm,←show (C:ℤ)=paperC from rfl]; exact_mod_cast small.retained.1
    largeWord := by rw [hs,ht]; exact valid_word _ _
    smallWord := by rw [hop,hfit]; exact valid_word _ _
    accepted := by rw [hm,hg]; exact tag_ok _ _
    sumEq := by
      rw [hg',←hn, val_eq s small,Context.P,hfit,hm,hg]
      ring }
  exact ⟨L,r,hg'⟩

/-- This finset counts actual ordered pairs with prescribed larger index,
orientation and smaller width. Both ordinary nearby cases are included. -/
noncomputable def nearbyPairs (n j w : ℕ) (s : Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (pairs A B n).filter fun ab => ∃ small large : Code,
    large.i=j ∧ small.i ≤ j ∧ 2*(j-small.i) ≤ width j ∧ e small.i ≤ e j ∧
    width small.i=w ∧ val s small=(if s then ab.2 else ab.1) ∧
    val (!s) large=(if s then ab.1 else ab.2)

private theorem recover_pair {a b : ℕ × ℕ} (s : Bool)
    (h : (if s then a.1 else a.2)=(if s then b.1 else b.2))
    (hsum : a.1+a.2=b.1+b.2) : a=b := by
  cases s <;> simp at h <;> apply Prod.ext <;> omega

theorem nearby_count (n j w : ℕ) (s : Bool) :
    (nearbyPairs n j w s).card ≤ 168 * (((100*paperC+1)*3)*(4*paperC)).toNat := by
  classical
  let F := nearbyPairs n j w s
  let bound := 168 * (((100*paperC+1)*3)*(4*paperC)).toNat
  change F.card ≤ bound
  by_cases hz : F.Nonempty
  · obtain ⟨ab₀,h₀⟩ := hz
    obtain ⟨a₀,b₀,hj₀,hij₀,hn₀,he₀,hw₀,_,_⟩ := (Finset.mem_filter.mp h₀).2
    have hs := nearby_scales a₀.active hij₀ hn₀
    have ratios : m j=2^w ∨ m j=4*2^w := by
      rcases hs with ⟨adj,jump⟩|⟨_,h,_⟩
      · have ha := (width_spec a₀.active).2.1.trans (Nat.sqrt_le_self _)
        have hb := (width_spec b₀.active).2.1.trans (Nat.sqrt_le_self _)
        rw [hj₀] at hb
        unfold e at he₀; omega
      · simpa [m,hw₀] using h
    let Z : ℕ := if m j=2^w then 1 else 4
    have zm : m j=Z*2^w := by rcases ratios with h|h <;> simp [Z,h]
    have hr : (Z:ℤ)=1 ∨ (Z:ℤ)=4 := by dsimp [Z]; split <;> simp
    let d : Context := { n := n, top := e j, side := kind (!s), mj := m j, m := (2^w:ℕ), γ := sg s, Z := Z
                         mLower := by have h := m_four a₀.active; unfold m at h; rw [hw₀] at h; exact_mod_cast (show 2 ≤ 2^w by omega)
                         scale := by exact_mod_cast zm
                         sign := by cases s <;> decide
                         ratio := hr }
    let value (r : (L : ℕ) × Rep d L) := radix d.top*(paperC*d.mj^2+(d.mj-d.γ)*r.2.s)+r.2.x
    have encode (ab : ↥F) : ∃ r : (L : ℕ) × Rep d L, value r = ((if s then ab.val.1 else ab.val.2 : ℕ):ℤ) := by
      obtain ⟨hab,sm,lg,hj,hij,hn,he,hw,hsm,hlg⟩ := Finset.mem_filter.mp ab.property
      have sum : ab.val.1+ab.val.2=n := (mem_pairs.mp hab).2.2
      have hsum : val s sm+val (!s) lg=n := by rw [hsm,hlg]; cases s <;> simp_all [add_comm]
      obtain exc|⟨_,_,scale⟩ := nearby_scales sm.active hij hn
      · have hwi := (width_spec sm.active).2.1.trans (Nat.sqrt_le_self _)
        have hwj := (width_spec lg.active).2.1.trans (Nat.sqrt_le_self _)
        rw [hj] at hwj; unfold e at he; omega
      obtain ⟨L,r,hr⟩ := embed s sm lg d (by change _ = (n:ℤ); exact_mod_cast hsum) (by simp [d,hj])
        (by simp [d,m,hw]) (by simp [d,hj]) rfl rfl (by rwa [hj]) (by rwa [hj])
      exact ⟨⟨L,r⟩,hr.trans (by rw [hlg])⟩
    let f := fun a : ↥F => Classical.choose (encode a)
    have inj : Function.Injective f := by
      intro a b eq
      have ha := Classical.choose_spec (encode a)
      have hb := Classical.choose_spec (encode b)
      change value (f a)=_ at ha
      change value (f b)=_ at hb
      rw [eq,hb] at ha
      have h₁ := (mem_pairs.mp (Finset.mem_filter.mp a.property).1).2.2
      have h₂ := (mem_pairs.mp (Finset.mem_filter.mp b.property).1).2.2
      exact Subtype.ext (recover_pair s (by exact_mod_cast ha.symm) (h₁.trans h₂.symm))
    let xs := F.attach.toList
    have hn : (xs.map f).Nodup := (Finset.nodup_toList F.attach).map inj
    have hh := nearbyRepresentationCount d (xs.map f) hn
    simpa [xs,bound] using hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp hz]

end Erdos1145.Construction
