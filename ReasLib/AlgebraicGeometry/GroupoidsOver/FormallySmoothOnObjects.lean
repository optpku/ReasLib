/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Formal smoothness on objects for groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` is formally
smooth on objects when every infinitesimal lifting problem against an affine
first-order thickening admits a solution whose restriction square commutes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace FormallySmoothOnObjects

end FormallySmoothOnObjects

namespace FormallySmoothOnObjects

end FormallySmoothOnObjects

end AlgebraicGeometry.Groupoids.Hom
