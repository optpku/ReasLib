/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.HomPresheaf.Isom
public import ReasLib.CategoryTheory.Fibered.Representable.Slice
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable

/-!
# Representable diagonal of a category fibred in groupoids

For a category fibred in groupoids over `(Sch/S)_fppf`, representability of the
diagonal by algebraic spaces is equivalent to algebraic-space Isom sheaves,
relative representability of Yoneda slices, and the corresponding statements
for 2-fibre products and for scheme-representable or space-representable test
objects.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
