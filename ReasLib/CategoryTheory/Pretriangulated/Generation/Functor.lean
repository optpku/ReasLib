/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Extension.Functor
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Stage

/-!
# Functoriality of Positive Generated Stages

This file transports positive object-generated stages along exact triangulated functors. The
comparison is deliberately one-sided: an exact functor sends objects built in a fixed stage into
the corresponding target stage, without asserting essential surjectivity onto that stage.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

section

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable (F : C ⥤ D) [F.CommShift ℤ] [Functor.IsTriangulated F]

namespace Generated.Stage

end Generated.Stage

end

end CategoryTheory.ObjectProperty
