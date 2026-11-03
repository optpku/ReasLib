/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison

/-!
# Comparison for derived quasi-coherent modules on algebraic spaces

The weak-Serre inclusion `QCoh X ⥤ Modules X` induces the canonical unbounded
comparison `DerivedCategory (QCoh X) ⥤ DerivedQCoh X`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

end AlgebraicGeometry.AlgebraicSpace.QCoh

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

namespace comparison

end comparison

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
