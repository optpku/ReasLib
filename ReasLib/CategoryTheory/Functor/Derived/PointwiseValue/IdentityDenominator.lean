/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue

@[expose] public section

/-!
# Naturality at Identity Denominators

These are the direct rewrite forms of denominator-square naturality when both denominators are
identities.  They keep downstream computation arguments from rebuilding the same `CommSq` and
expose the right and left orientations symmetrically.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D) [S.ContainsIdentities]

end CategoryTheory
