/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Divided powers over torsion-free rings

Over a ring that is torsion-free as a `ℤ`-module, the factorial formula
determines divided powers uniquely. This leaf packages that principle and its
generator criterion independently of any chapter file.
-/

@[expose] public section

universe u

namespace DividedPowers

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- The positive divided-power operations, with codomain restricted to the
distinguished ideal. -/
@[stacks 07GM "positive divided powers"]
abbrev dpowPos (hI : DividedPowers I) (n : ℕ+) : I → I := fun x ↦
  ⟨hI.dpow n x, hI.dpow_mem n.2.ne' x.2⟩

end DividedPowers

namespace Ideal

variable {A : Type u} [CommRing A]

/-- A family of ideal-valued operations satisfies the factorial divided-power
formula. -/
@[stacks 07GM "(3) factorial formula"]
def HasDividedPowerFormula (I : Ideal A) (γ : ℕ+ → I → I) : Prop :=
  ∀ n : ℕ+, ∀ x : I,
    ((n : ℕ).factorial : A) * (γ n x : A) = (x : A) ^ (n : ℕ)

/-- An ideal has generators whose positive powers have the factorial
divisibility required for divided powers. -/
@[stacks 07GM "(4) generator criterion"]
def HasDividedPowerGenerators (I : Ideal A) : Prop :=
  ∃ S : Set A, Ideal.span S = I ∧
    ∀ ⦃x : A⦄, x ∈ S → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      x ^ n ∈ Ideal.span {(n.factorial : A)} • I

end Ideal
