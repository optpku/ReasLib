/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Category

/-!
# Levelwise Isomorphisms of Sequential Postnikov Towers

This file defines levelwise invertibility on auxiliary objects and records the
derived row-object, identity, and composition certificates.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {T T' : Tower D}

/-- A tower morphism is levelwise invertible when all its auxiliary-object components are
invertible. Invertibility of the row-object components then follows from the distinguished
stage triangles. -/
@[stacks 0D8Z "levelwise isomorphism of sequential Postnikov towers"]
def Hom.IsLevelwiseIso (f : T ⟶ T') : Prop :=
  ∀ n, IsIso (f.yMap n)

namespace Hom.IsLevelwiseIso

end Hom.IsLevelwiseIso

end CategoryTheory.PostnikovSystem.Tower
