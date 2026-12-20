/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor

/-!
# Mapping actions in Cartesian monoidal categories

Braided monoidal functors between Cartesian monoidal categories transport group actions and
pseudo-torsors.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonObj MonoidalLeftAction

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] (G : Grp C) (X : Mod C G.X)

/-- The action morphism obtained by applying a braided monoidal functor. -/
def mapModSmul :
    (F.mapGrp.obj G).X ⊗ F.obj X.X ⟶ F.obj X.X :=
  Functor.LaxMonoidal.μ F G.X X.X ≫ F.map X.mod.smul

end CategoryTheory.Functor
