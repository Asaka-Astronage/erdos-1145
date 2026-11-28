module

public import NearbyWidth

@[expose] public section

/-! Erdős–Sárközy #1145, §5.6. Folding a single aligned block of 2w bits.
All binary digits of the input belong to one parity class, and w is odd. -/
namespace Erdos1145.FarFold

def ParityWord (p x : Nat) : Prop := ∀ i, i % 2 ≠ p → x.testBit i = false

def lo (w x : Nat) := x % 2^w
def hi (w x : Nat) := (x / 2^w) % 2^w

private theorem loMask {p w x} (hx : ParityWord p x) :
    ∀ i, i%2 ≠ p → (lo w x).testBit i = false := by
  intro i h
  simp [lo, Nat.testBit_mod_two_pow, hx i h]

private theorem hiMask {p w x} (hw : w%2 = 1) (hx : ParityWord p x) :
    ∀ i, i%2 = p → (hi w x).testBit i = false := by
  intro i h
  have hother : (i+w)%2 ≠ p := by omega
  simp [hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hx _ hother]

private theorem fold_or {p w x y} (hw : w%2 = 1) (hx : ParityWord p x)
    (hy : ParityWord p y) :
    lo w x + hi w y = lo w x ||| hi w y := by
  have hp : 0 < 2^w := Nat.two_pow_pos w
  let a := BitVec.ofNatLT (lo w x) (Nat.mod_lt _ hp)
  let b := BitVec.ofNatLT (hi w y) (Nat.mod_lt _ hp)
  have hzero : a &&& b = 0#w := by
    apply BitVec.eq_of_toNat_eq
    change lo w x &&& hi w y = 0
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i%2 = p
    · simp [hiMask hw hy i h]
    · simp [loMask hx i h]
  have hadd := BitVec.toNat_add_of_and_eq_zero hzero
  rw [BitVec.add_eq_or_of_and_eq_zero a b hzero] at hadd
  exact hadd.symm

private theorem foldSmall {p w x y} (hw : w%2 = 1) (hx : ParityWord p x)
    (hy : ParityWord p y) : lo w x + hi w y < 2^w := by
  rw [fold_or hw hx hy]
  exact Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem foldUnique {p w x y u v} (hw : w%2 = 1)
    (hx : ParityWord p x) (hy : ParityWord p y)
    (hu : ParityWord p u) (hv : ParityWord p v)
    (heq : lo w x + hi w y = lo w u + hi w v) :
    lo w x = lo w u ∧ hi w y = hi w v := by
  rw [fold_or hw hx hy, fold_or hw hu hv] at heq
  have hbit (i : Nat) := congrArg (fun a : Nat => a.testBit i) heq
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i%2 = p
    · simpa [hiMask hw hy i h, hiMask hw hv i h] using hbit i
    · rw [loMask hx i h, loMask hu i h]
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i%2 = p
    · rw [hiMask hw hy i h, hiMask hw hv i h]
    · simpa [loMask hx i h, loMask hu i h] using hbit i

private theorem split (w x : Nat) :
    (x : Int) = (lo w x : Int) + (2^w : Nat)*(hi w x : Int) +
      (x / (2^w * 2^w) : Nat)*(2^w : Nat)^2 := by
  have ha := Nat.mod_add_div x (2^w)
  have hb := Nat.mod_add_div (x/2^w) (2^w)
  rw [Nat.div_div_eq_div_mul] at hb
  change lo w x + 2^w*(x/2^w) = x at ha
  change hi w x + 2^w*(x/(2^w*2^w)) = x/2^w at hb
  rw [← hb] at ha
  exact_mod_cast (show x = lo w x + 2^w*hi w x + x/(2^w*2^w)*(2^w)^2 by grind)

private theorem recover {w x y : Nat}
    (hblock : x/(2^w*2^w) = y/(2^w*2^w))
    (hl : lo w x = lo w y) (hh : hi w x = hi w y) : x = y := by
  have a := split w x
  rw [hblock, hl, hh, ← split] at a
  omega

/-- Modulo 2^w+1, each residue occurs at most once per aligned block. -/
theorem plus_stride_unique {p w x y : Nat} (hw : w%2 = 1)
    (hx : ParityWord p x) (hy : ParityWord p y)
    (hblock : x/(2^w*2^w) = y/(2^w*2^w))
    (hr : (x : Int) % ((2^w : Nat)+1 : Int) = (y : Int) % ((2^w : Nat)+1 : Int)) :
    x = y := by
  let m : Int := (2^w : Nat)
  let f : Nat → Nat → Int := fun a b => (lo w a : Int) + (hi w b : Int)
  have hxS := split w x
  have hyS := split w y
  rw [hblock] at hxS
  have hdiff : (x : Int)-y =
      (f x y-f y x) + (m+1)*((hi w x : Int)-hi w y) := by
    dsimp [f, m]; grind only
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr
  rw [hdiff, Int.add_mul_emod_self_left] at hm
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hm
  have hsmall {a b : Nat} (ha : ParityWord p a) (hb : ParityWord p b) : f a b < m+1 := by
    have H := foldSmall hw ha hb
    have h : f a b < m := by dsimp [f, m]; exact_mod_cast H
    omega
  rw [Int.emod_eq_of_lt (by dsimp [f]; omega) (hsmall hx hy),
      Int.emod_eq_of_lt (by dsimp [f]; omega) (hsmall hy hx)] at hmod
  have heq : lo w x + hi w y = lo w y + hi w x := by dsimp [f] at hmod; omega
  obtain ⟨hl, hh⟩ := foldUnique hw hx hy hy hx heq
  exact recover hblock hl hh.symm

/-- The modulo-(2^w−1) class splits into at most two elements, distinguished
by the Boolean flag that the carry-free folded word is 2^w−1. -/
theorem minus_stride_unique_with_flag {p w x y : Nat} (hw : w%2 = 1)
    (hx : ParityWord p x) (hy : ParityWord p y)
    (hblock : x/(2^w*2^w) = y/(2^w*2^w))
    (hr : (x : Int) % ((2^w : Nat)-1 : Int) = (y : Int) % ((2^w : Nat)-1 : Int))
    (flag : (lo w x + hi w x = 2^w-1) ↔ (lo w y + hi w y = 2^w-1)) :
    x = y := by
  let m : Int := (2^w : Nat)
  let f : Nat → Int := fun a => (lo w a : Int) + (hi w a : Int)
  have hxS := split w x
  have hyS := split w y
  rw [hblock] at hxS
  have hdiff : (x : Int)-y = (f x-f y) + (m-1)*((hi w x : Int)-hi w y) := by
    dsimp [f, m]; grind only
  have hr' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr
  rw [hdiff, Int.add_mul_emod_self_left] at hr'
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hr'
  have hxs := foldSmall hw hx hx
  have hys := foldSmall hw hy hy
  have heq : lo w x + hi w x = lo w y + hi w y := by
    by_cases htop : lo w x + hi w x = 2^w-1
    · exact htop.trans (flag.mp htop).symm
    · have hytop := fun h => htop (flag.mpr h)
      have natx : lo w x + hi w x + 1 < 2^w := by omega
      have naty : lo w y + hi w y + 1 < 2^w := by omega
      have intx : f x + 1 < m := by dsimp [f, m]; exact_mod_cast natx
      have inty : f y + 1 < m := by dsimp [f, m]; exact_mod_cast naty
      rw [Int.emod_eq_of_lt (by dsimp [f]; omega) (show f x < m-1 by omega),
          Int.emod_eq_of_lt (by dsimp [f]; omega) (show f y < m-1 by omega)] at hmod
      dsimp [f] at hmod
      omega
  obtain ⟨hl, hh⟩ := foldUnique hw hx hx hy hy heq
  exact recover hblock hl hh

/-- Translate the manuscript's base-four digit words to their binary parity
mask. This covers any length, including words shorter than w. -/
theorem parity_of_word {side : NearbyWidth.Side} {L x : Nat}
    (hx : NearbyWidth.Word side L (x : Int)) :
    ParityWord (match side with | .a => 0 | .b => 1) x := by
  intro i hpar
  let k := i/2
  have heq : (4 : Nat)^k = 2^(2*k) := by
    rw [Nat.pow_mul]
  have heqL : (4 : Nat)^L = 2^(2*L) := by
    rw [Nat.pow_mul]
  by_cases h : k < L
  · have hd := hx.2.2 k h
    let q := x/4^k
    have hbase : (NearbyWidth.radix k : Int) = ((4^k : Nat) : Int) := by
      simp [NearbyWidth.radix]
    rw [hbase] at hd
    cases side with
    | a =>
      change i%2 ≠ 0 at hpar
      have hi : i = 1+(2*k) := by dsimp [k]; omega
      have hq : q%4 = 0 ∨ q%4 = 1 := by
        simp only [NearbyWidth.nonzeroDigit] at hd
        dsimp [q]; exact_mod_cast hd
      rw [hi, Nat.testBit_add, ← heq]
      change q.testBit 1 = false
      simp [Nat.testBit_eq_decide_div_mod_eq]
      omega
    | b =>
      change i%2 ≠ 1 at hpar
      have hi : i = 0+(2*k) := by dsimp [k]; omega
      have hq : q%4 = 0 ∨ q%4 = 2 := by
        simp only [NearbyWidth.nonzeroDigit] at hd
        dsimp [q]; exact_mod_cast hd
      rw [hi, Nat.testBit_add, ← heq]
      change q.testBit 0 = false
      simp [Nat.testBit_zero]
      omega
  · have hxL : x < 4^L := by
      have hh := hx.2.1
      unfold NearbyWidth.radix at hh
      exact_mod_cast hh
    rw [heqL] at hxL
    have hi : 2*L ≤ i := by dsimp [k] at h; omega
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxL (Nat.pow_le_pow_right (by decide) hi))

end Erdos1145.FarFold
