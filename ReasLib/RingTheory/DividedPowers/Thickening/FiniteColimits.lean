/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Thickening.Algebra
public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Preserves
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Algebra.Category.Ring.Under.Basic

/-!
# Finite colimit interfaces for divided power thickenings

This module re-exports the quotient algebra of a divided power thickening
and the category of commutative rings under a fixed ring. It also re-exports
the functorial preservation classes for finite limits and colimits, including
the classes for finite nonempty diagrams.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DividedPowerThickening

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

end DividedPowerThickening
