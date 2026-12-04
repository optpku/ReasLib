/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base

/-!
# Base projections for categories fibred in groupoids over schemes

This module re-exports categories fibred in groupoids over the slice category of schemes
over a base scheme. It also re-exports the universe-resized identity fibration over a
base category, its canonical section, and the projection from a category fibred in
groupoids to this base object.
-/

@[expose] public section

universe u

open CategoryTheory
open FiberedCategoryOver.Groupoids

namespace AlgebraicGeometry

end AlgebraicGeometry
