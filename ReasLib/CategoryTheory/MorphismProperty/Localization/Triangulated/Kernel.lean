/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization

@[expose] public section

/-!
# Kernels of Triangulated Localizations

This leaf compares a triangulation-compatible morphism property with the cone-defined morphism
property associated to the kernel of its localization functor.
-/

universe v u

namespace CategoryTheory.MorphismProperty.Localization

open Limits ObjectProperty Pretriangulated

variable {C : Type u} [Category.{v} C]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (W : MorphismProperty C) [W.IsCompatibleWithTriangulation]

end CategoryTheory.MorphismProperty.Localization
