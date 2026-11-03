/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.Derived.Pointwise
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total

@[expose] public section

/-!
# Total Pointwise-Derived Adjunctions

This file owns the Hom-equivalence, core Hom-equivalence, and adjunction obtained by globalizing
the pointwise derived adjunction over localization categories.
-/

open CategoryTheory
open CategoryTheory.MorphismProperty

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction.Total

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  {F : D ⥤ D'} {G : D' ⥤ D}

end CategoryTheory.Adjunction.Total
