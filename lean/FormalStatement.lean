/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import GlobalProof
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.Group.Indicator

@[expose] public section

/-! Portable statement adapter. The three definitions below are taken from
google-deepmind/formal-conjectures, commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8.
The definitions of the indicator, convolution and conjecture have the same
bodies as upstream. The antidiagonal namespace was opened for mathlib v4.37.
The upstream conjecture declaration is not imported. -/

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

scoped notation "𝟙_" A:max => indicatorOne A

end Set

namespace AdditiveCombinatorics

open Finset Set Finset.HasAntidiagonal

variable {R : Type*} [Semiring R]

def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

end AdditiveCombinatorics

open Set Filter Pointwise Topology AdditiveCombinatorics

namespace Erdos1145

def Erdos1145Prop : Prop :=
  ∀ ⦃A B : Set ℕ⦄ (_ : A.Infinite) (_ : B.Infinite),
    Tendsto (fun n ↦ (Nat.nth (· ∈ A) n : ℝ) / (Nat.nth (· ∈ B) n : ℝ)) atTop (𝓝 1) →
    (∀ᶠ n in atTop, n ∈ A + B) →
    limsup (fun n => ↑(((𝟙_A ∗ 𝟙_B) : ℕ → ℕ) n)) atTop = (⊤ : ℕ∞)

open Construction

theorem convolution_count (X Y : Set ℕ) (n : ℕ) :
    ((𝟙_X ∗ 𝟙_Y) : ℕ → ℕ) n = (pairs X Y n).card := by
  classical
  simp only [sumConv,Set.indicatorOne,Set.indicator, pairs,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases x : p.1 ∈ X <;> by_cases y : p.2 ∈ Y <;> simp [x,y]

/-- The negative answer in the quantifiers and notation of the upstream
problem: indicator convolution, eventual sumset membership and ENat limsup. -/
theorem not_erdos1145Prop : ¬ Erdos1145Prop := by
  intro conj
  have covered : ∀ᶠ n in atTop, n ∈ A+B := by
    filter_upwards [eventually_ge_atTop (5*start first)] with n hn
    obtain ⟨a,ha,b,hb,hs⟩ := eventual_coverage (n:=n) (by omega)
    exact ⟨a,ha,b,hb,hs⟩
  have inf := conj A_infinite B_infinite rank_ratio covered
  have upper : limsup (fun n => (↑(((𝟙_A ∗ 𝟙_B) : ℕ → ℕ) n) : ℕ∞)) atTop ≤
      ((10^7*C^2:ℕ):ℕ∞) := by
    apply limsup_le_of_le (by isBoundedDefault)
    apply Eventually.of_forall
    intro n
    rw [convolution_count]
    exact_mod_cast (representation_bound n).le
  rw [inf] at upper
  exact (WithTop.coe_lt_top _).not_ge upper

end Erdos1145
