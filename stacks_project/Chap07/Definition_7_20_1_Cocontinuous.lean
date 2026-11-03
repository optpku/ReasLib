/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Precoverage.Cocontinuous
public import ReasLib.CategoryTheory.Sites.PrecoverageSite

/-!
# Cocontinuity for selected precoverages

A site precoverage supplies the covering-basis hypothesis needed to pass from
selected-cover cocontinuity to cocontinuity for the generated topology.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor.Precoverage

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

end CategoryTheory.Functor.Precoverage
