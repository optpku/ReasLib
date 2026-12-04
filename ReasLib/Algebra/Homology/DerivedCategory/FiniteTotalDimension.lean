/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.GradedObject.Duality
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Compact
public import ReasLib.RingTheory.GlobalDimension.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Finite total dimension in derived categories

This module re-exports finite total dimension and duality for graded vector spaces,
the theory of perfect and compact objects in derived categories, and finite global
dimension for rings. It also exposes change-of-rings functors for modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory

variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
  [FiniteDimensional k (Rᵐᵒᵖ)] [IsFiniteGlobalDimensionRing (Rᵐᵒᵖ)]

end CategoryTheory.DerivedCategory
