/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Comparison
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived.LowerShriek
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived lower shriek of constant abelian sheaves

The derived lower-shriek adjunction transposes the constant-sheaf restriction
comparison to a canonical morphism between degree-zero constant sheaves.
-/

@[expose] public section

noncomputable section

universe u z

namespace CategoryTheory.Functor.AbelianLowerShriek.derived

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D) (f : C ⥤ D)
variable [f.IsContinuous J K] [UnivLE.{u + 1, z}] [f.IsCocontinuous J K]
variable [HasSheafify J AddCommGrpCat.{z}] [HasSheafify K AddCommGrpCat.{z}]
variable [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{z}, f.op.HasLeftKanExtension P]

end CategoryTheory.Functor.AbelianLowerShriek.derived
