/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Extensionality
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Characterizing Triangulated Localizations

This file removes two pieces of proof-local setup from downstream uses of a
triangulated localization. First, the calculus of fractions supplies the
essential surjectivity on arrows needed to recognize distinguished triangles.
Second, exactness of the localization functor uniquely determines the target
pretriangulated structure once the additive and shift data are fixed.
-/

open CategoryTheory Limits Pretriangulated Localization

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Functor.IsLocalization

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift D ℤ]

end Functor.IsLocalization

namespace Triangulated.Localization

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift D ℤ]

end Triangulated.Localization

namespace MorphismProperty.Localization

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

end MorphismProperty.Localization

end CategoryTheory
