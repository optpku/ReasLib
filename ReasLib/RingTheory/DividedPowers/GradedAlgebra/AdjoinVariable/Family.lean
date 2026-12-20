/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Data.Finset.Basic
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Hom
public import Mathlib.RingTheory.DividedPowers.Basic

/-!
# Adjoining an indexed family to a graded divided-power algebra

This file owns the relative universal property for adjoining a family of homogeneous generators in
one degree.  The parity of that degree is not baked into the owner: in odd degree the generators
have exterior behavior, while in even degree their divided monomials are controlled by the target
divided powers.  This is the reusable formal layer behind finite-subset constructions of Tate
algebras.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w x y

namespace DividedPowerGradedAlgebra

variable {R : Type u} [CommRing R]

namespace Adjoin

namespace Presentation

variable  {d : ℕ} {J : Type w}

end Presentation

namespace Family

variable  {d : ℕ} {J : Type w}

namespace IsComparison

end IsComparison

namespace FiniteSubset

variable {I : Type w}

/-- The inclusion of finite generator subtypes associated with `E ⊆ F`. -/
def inclusion {E F : Finset I} (h : E ⊆ F) : E → F :=
  fun i ↦ ⟨i, h i.property⟩

end FiniteSubset

end Family

end Adjoin

end DividedPowerGradedAlgebra
