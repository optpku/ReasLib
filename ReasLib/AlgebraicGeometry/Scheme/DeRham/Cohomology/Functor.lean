/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import Mathlib.CategoryTheory.GradedObject

/-!
# Imports for graded de Rham cohomology over a field

This module re-exports the category of schemes over `Spec k` for a field `k`,
graded objects, and the imports for pullback on de Rham cohomology. These provide
the setting for viewing de Rham cohomology as a contravariant graded construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Cohomology

variable {k : Type u} [Field k]

end AlgebraicGeometry.Scheme.DeRham.Cohomology
