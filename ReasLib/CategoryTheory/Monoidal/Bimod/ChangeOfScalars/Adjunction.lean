/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adjunctions for change of scalars of module objects

Extension of scalars for right modules is left adjoint to restriction of scalars.  More
generally, a monoidal adjunction transports this construction across the ambient categories:
a morphism `F(A) ⟶ B` determines base change from `A`-modules to `B`-modules, whose right
adjoint is monoidal transport by `G` followed by restriction along the adjoint mate
`A ⟶ G(B)`.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

noncomputable section

universe uC vC uD vD

namespace CategoryTheory.Bimod

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable {A B : Mon C}

end CategoryTheory.Bimod

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
variable [F.Monoidal] [G.LaxMonoidal] [adj.IsMonoidal]

/-- The adjoint mate of a target monoid morphism `F(A) ⟶ B`. -/
@[stacks 0FRU "adjoint mate of the coefficient morphism"]
noncomputable def rightModuleMate {A : Mon C} {B : Mon D}
    (f : F.mapMon.obj A ⟶ B) : A ⟶ G.mapMon.obj B :=
  adj.mapMon.homEquiv A B f

section

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

end

end CategoryTheory.Adjunction

end
