module

public import Std

@[expose] public section

/-!
# Nearby indices in Erdős problem 1145, §6.2

The two fractions in `PrefixData` are fixed across the comparison: these
are R/Pⱼ and ρ_Z/mⱼ in the manuscript. Both signs of the prefix difference,
and modular wraparound at negative values, are included.
-/
namespace Erdos1145.NearbyWidth

def radix (k : Nat) : Int := 4^k

theorem radix_pos (k : Nat) : 0 < radix k := Int.pow_pos (by decide)

theorem radix_add (a b : Nat) : radix (a+b) = radix a * radix b := Int.pow_add _ _ _

theorem radix_dvd {a b : Nat} (hle : a ≤ b) : radix a ∣ radix b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨radix d, radix_add _ _⟩

inductive Side | a | b

def nonzeroDigit : Side → Int | .a => 1 | .b => 2

/-- A canonical number with precisely the allowed base-4 digits below k. -/
def Word (side : Side) (k : Nat) (x : Int) : Prop :=
  0 ≤ x ∧ x < radix k ∧ ∀ i < k,
    (x / radix i) % 4 = 0 ∨ (x / radix i) % 4 = nonzeroDigit side

/-- The image modulo 4^K of the union of the two same-side difference sets. -/
def Forbidden (K : Nat) (x : Int) : Prop :=
  ∃ side a b, Word side K a ∧ Word side K b ∧ (a-b) % radix K = x % radix K

def Admissible (K : Nat) (C H : Int) : Prop :=
  ¬Forbidden K H ∧ ¬Forbidden K (H+1) ∧
  ∀ z : Int, z = 1 ∨ z = 4 → ∀ η : Int, -12 ≤ η → η ≤ 12 →
    ¬Forbidden K ((z+1)*H/z-C+η)

/-- Dropping low digits after reduction is valid for all signed integers. -/
theorem wrappedUpper (x p q : Int) (hq : 0 < q) :
    (x % (p*q)) / q = (x/q) % p := by
  rw [Int.emod_def x (p*q), Int.emod_def (x/q) p,
    Int.ediv_ediv_of_nonneg (Int.le_of_lt hq), Int.mul_comm q p]
  have heq : x - p*q*(x/(p*q)) = x + (-p*(x/(p*q)))*q := by grind
  rw [heq, Int.add_mul_ediv_right _ _ (by omega)]
  grind

theorem wordUpper {side L s x} (h : Word side (L+s) x) :
    Word side L (x / radix s) := by
  obtain ⟨hx, hlt, hd⟩ := h
  refine ⟨Int.ediv_nonneg hx (Int.le_of_lt (radix_pos _)),
    Int.ediv_lt_of_lt_mul (radix_pos _) (by rwa [← radix_add]), ?_⟩
  intro i hi
  rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt (radix_pos _)), ← radix_add]
  exact hd (s+i) (by omega)

theorem wordLow {side K L x} (h : Word side L x) (hKL : K ≤ L) :
    Word side K (x % radix K) := by
  have hp := radix_pos K
  refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp, ?_⟩
  intro i hi
  obtain ⟨d, deq⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ K by omega)
  have split : radix K = radix (1+d) * radix i := by
    rw [← radix_add]; congr 1; omega
  have dv : (4 : Int) ∣ radix (1+d) := ⟨radix d, radix_add 1 d⟩
  rw [split, wrappedUpper _ _ _ (radix_pos _), Int.emod_emod_of_dvd _ dv]
  exact h.2.2 i (by omega)

structure PrefixData where
  rNum : Int
  rDen : Int
  tNum : Int
  tDen : Int
  rDenPos : 0 < rDen
  tDenPos : 0 < tDen

def prefixAt (a b : Int) (L : Nat) : Int := radix L * a / b

def signedPrefix (data : PrefixData) (γ : Int) (L : Nat) : Int :=
  prefixAt data.rNum data.rDen L - γ * prefixAt data.tNum data.tDen L

theorem prefixDrop (a b : Int) (hb : 0 < b) (L s : Nat) :
    prefixAt a b (L+s) / radix s = prefixAt a b L := by
  unfold prefixAt
  rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt hb), radix_add]
  have rearrange : radix L * radix s * a = (radix L*a) * radix s := by grind
  rw [rearrange, Int.mul_ediv_mul_of_pos_left _ _ (radix_pos _)]

/-- The hypotheses on the offset are the two bounds of (3), with the first
    multiplied by the positive integer Z. The digit hypothesis is (2)
    together with the allowed digits of h. -/
structure Candidate (side : Side) (K : Nat) (C γ Z : Int) (data : PrefixData)
    (L : Nat) where
  tag : Int
  offset : Int
  minLength : K ≤ L
  accepted : Admissible K C tag
  digits : Word side L ((signedPrefix data γ L + offset) % radix L)
  offsetLower : -10*C < offset
  offsetUpper : offset < 10*C
  errorLower : -8*Z < Z*(offset+C) - (Z+1)*tag
  errorUpper : Z*(offset+C) - (Z+1)*tag < 8*Z

private theorem carryBound {q r u B γ : Int} (hq : 0 < q)
    (hsign : γ = 1 ∨ γ = -1) (hr : 0 ≤ r ∧ r < q) (hu : 0 ≤ u ∧ u < q)
    (hB : -q < 2*B ∧ 2*B < q) :
    -2 ≤ (r-γ*u+B)/q ∧ (r-γ*u+B)/q ≤ 2 := by
  rcases hsign with rfl | rfl <;>
    simp only [Int.one_mul, Int.neg_mul, Int.le_ediv_iff_mul_le hq,
      Int.ediv_le_iff_le_mul hq] <;> omega

private theorem floorError {Z C H B carry : Int} (hz : 0 < Z)
    (hlo : -8*Z < Z*(B+C)-(Z+1)*H) (hhi : Z*(B+C)-(Z+1)*H < 8*Z)
    (hc : -2 ≤ carry ∧ carry ≤ 2) :
    -12 ≤ B-carry-((Z+1)*H/Z-C) ∧ B-carry-((Z+1)*H/Z-C) ≤ 12 := by
  have h1 : B+C-8 ≤ (Z+1)*H/Z := by
    apply (Int.le_ediv_iff_mul_le hz).2
    rw [Int.sub_mul, Int.mul_comm (B+C) Z]
    omega
  have h2 : (Z+1)*H/Z ≤ B+C+8 := by
    apply (Int.ediv_le_iff_le_mul hz).2
    rw [Int.add_mul (B+C) 8 Z, Int.mul_comm (B+C) Z]
    omega
  omega

/-- Two candidates for the same n,j,γ,Z satisfy 4^(long-short) ≤ 20C.
    The higher digit block of the long candidate forces the short candidate's
    admissible tag into a forbidden difference if that separation is exceeded. -/
theorem twoCandidateWidth {side K C γ Z data L s}
    (hγ : γ = 1 ∨ γ = -1) (hZ : Z = 1 ∨ Z = 4)
    (short : Candidate side K C γ Z data L)
    (long : Candidate side K C γ Z data (L+s)) : radix s ≤ 20*C := by
  apply Classical.byContradiction
  intro hn
  have hgap : 20*C < radix s := by omega
  let q := radix s
  let r := prefixAt data.rNum data.rDen (L+s) % q
  let u := prefixAt data.tNum data.tDen (L+s) % q
  let tail := r-γ*u+long.offset
  let carry := tail/q
  have hq : 0 < q := radix_pos _
  have rSplit : prefixAt data.rNum data.rDen (L+s) =
      prefixAt data.rNum data.rDen L * q + r := by
    dsimp [q,r]; rw [← prefixDrop _ _ data.rDenPos L s, Int.ediv_mul_add_emod]
  have tSplit : prefixAt data.tNum data.tDen (L+s) =
      prefixAt data.tNum data.tDen L * q + u := by
    dsimp [q,u]; rw [← prefixDrop _ _ data.tDenPos L s, Int.ediv_mul_add_emod]
  have htail : signedPrefix data γ (L+s) + long.offset =
      tail + signedPrefix data γ L * q := by
    unfold signedPrefix
    rw [rSplit, tSplit]
    dsimp only [tail]
    grind
  have hr : 0 ≤ r ∧ r < q :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hq⟩
  have hu : 0 ≤ u ∧ u < q :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hq⟩
  have hb : -q < 2*long.offset ∧ 2*long.offset < q := by
    have := long.offsetLower; have := long.offsetUpper; dsimp [q]; omega
  have hcarry : -2 ≤ carry ∧ carry ≤ 2 := carryBound hq hγ hr hu hb
  have hupper := wordUpper long.digits
  rw [radix_add, wrappedUpper _ _ _ hq, htail,
    Int.add_mul_ediv_right _ _ (by omega)] at hupper
  have top : Word side L ((signedPrefix data γ L + carry) % radix L) := by
    simpa only [Int.add_comm, carry] using hupper
  let X := signedPrefix data γ L
  let S := radix K
  have hshort := wordLow short.digits short.minLength
  have hlong := wordLow top short.minLength
  rw [Int.emod_emod_of_dvd _ (radix_dvd short.minLength)] at hshort hlong
  have forbidden : Forbidden K (short.offset-carry) := by
    refine ⟨side, (X+short.offset)%S, (X+carry)%S, hshort, hlong, ?_⟩
    change (((X+short.offset)%S - (X+carry)%S)%S) = (short.offset-carry)%S
    rw [← Int.sub_emod]
    congr 1
    omega
  let η := short.offset-carry-((Z+1)*short.tag/Z-C)
  have heta : -12 ≤ η ∧ η ≤ 12 :=
    floorError (by rcases hZ with rfl | rfl <;> decide)
      short.errorLower short.errorUpper hcarry
  have hbad := short.accepted.2.2 Z hZ η heta.1 heta.2
  have eq : (Z+1)*short.tag/Z-C+η = short.offset-carry := by dsimp [η]; omega
  exact hbad (eq ▸ forbidden)

/-- The constants of §1. -/
def paperC : Int := 80000 * radix 48

private theorem radix_mono {a b : Nat} (h : a ≤ b) : radix a ≤ radix b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : (1 : Int) ≤ radix d := by have := radix_pos d; omega
  have hprod := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt (radix_pos a))
  simpa only [radix_add, Int.mul_one] using hprod

private theorem minimumOfWitness (P : Nat → Prop) {n : Nat} (h : P n) :
    ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hPk⟩ := smaller
      exact ih k hk hPk
    · exact ⟨n, h, fun i hi => by
        apply Classical.byContradiction
        intro hni
        exact smaller ⟨i, by omega, hi⟩⟩

private theorem intervalCover (P : Nat → Prop) (width : Nat)
    (sep : ∀ L s, P L → P (L+s) → s < width) :
    ∃ start, ∀ L, P L → L ∈ List.range' start width := by
  by_cases hx : ∃ n, P n
  · obtain ⟨n, hn⟩ := hx
    obtain ⟨start, h0, hmin⟩ := minimumOfWitness P hn
    refine ⟨start, ?_⟩
    intro L hL
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hmin L hL)
    exact List.mem_range'.2 ⟨d, sep start d h0 hL, by simp⟩
  · exact ⟨0, fun L hL => False.elim (hx ⟨L, hL⟩)⟩

/-- The exception D < 100C, still subject to m = 4^L D and D ≥ 1. -/
def SmallQuotient (m : Int) (L : Nat) : Prop :=
  ∃ D : Int, m = radix L * D ∧ 1 ≤ D ∧ D < 100 * paperC

private theorem smallQuotientSeparation {m L s} (h₁ : SmallQuotient m L)
    (h₂ : SmallQuotient m (L+s)) : s < 60 := by
  obtain ⟨d, hd, _, hl⟩ := h₁
  obtain ⟨e, he, hp, _⟩ := h₂
  rw [radix_add, Int.mul_assoc] at he
  have eq := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (radix_pos L)) (hd.symm.trans he)
  have le := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt (radix_pos s))
  rw [Int.mul_one, ← eq] at le
  have hconst : 100 * paperC < radix 60 := by decide
  apply Classical.byContradiction
  intro h
  have := radix_mono (show 60 ≤ s by omega)
  omega

/-- At fixed n,j,γ,Z, m=mⱼ/Z is fixed. These are the three alternatives
    in §6.2.8–12. The short-length and small-quotient alternatives require
    no tag assumptions. -/
def EligibleLength (side : Side) (γ Z m : Int) (data : PrefixData) (L : Nat) : Prop :=
  L < 48 ∨ SmallQuotient m L ∨ Nonempty (Candidate side 48 paperC γ Z data L)

/-- At most 48 + 60 + 60 distinct eligible lengths for one fixed Z. -/
theorem eligibleLengthCount {side γ Z m data} (hγ : γ = 1 ∨ γ = -1)
    (hZ : Z = 1 ∨ Z = 4) (lengths : List Nat) (hd : lengths.Nodup)
    (helig : ∀ L ∈ lengths, EligibleLength side γ Z m data L) :
    lengths.length ≤ 168 := by
  obtain ⟨exStart, hex⟩ := intervalCover (SmallQuotient m) 60
    (fun _ _ h1 h2 => smallQuotientSeparation h1 h2)
  obtain ⟨regStart, hreg⟩ := intervalCover
    (fun L => Nonempty (Candidate side 48 paperC γ Z data L)) 60 (by
      intro L s ⟨short⟩ ⟨long⟩
      have bound := twoCandidateWidth hγ hZ short long
      have hconst : 20 * paperC < radix 60 := by decide
      apply Classical.byContradiction
      intro h
      have := radix_mono (show 60 ≤ s by omega)
      omega)
  let cover := List.range 48 ++ List.range' exStart 60 ++ List.range' regStart 60
  have hsub : lengths ⊆ cover := by
    intro L hL
    simp only [cover, List.mem_append, List.mem_range]
    rcases helig L hL with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (hex L h))
    · exact Or.inr (hreg L h)
  simpa [cover] using hd.length_le_of_subset hsub

end Erdos1145.NearbyWidth
