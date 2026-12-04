/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Completed.Pushforward
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived.Canonical
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Higher direct image imports for completed crystalline sites

This module brings together the completed crystalline site and pushforward
imports with right derived functors and the Milnor construction for sequential
inverse systems. The latter forms a cokernel of the difference map on the
product of the terms in the system.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CompletedCris

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

end CompletedCris
