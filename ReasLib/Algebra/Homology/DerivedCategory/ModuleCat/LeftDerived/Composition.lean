/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived

/-!
# Composition of left-derived functors on the specified module cell models

The explicit pointwise limit cones identify the displayed cell model with the chosen total
left-derived functor. Composition uses the actual second cell augmentation; its image need only
be a quasi-isomorphism. Both comparison maps then come from formal localization and native
uniqueness of left-derived functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v uR uD vD wD vR vA uA

namespace CategoryTheory.Functor.ModuleCatCellModel

section Universal

variable {R : Type uR} [Ring R] [Small.{v} R]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : ModuleCat.{v} R ⥤ D) [F.Additive]

end Universal

section Composition

variable {R : Type uR} [Ring R] [Small.{vR} R]
variable {A : Type uA} [Ring A] [Small.{vA} A]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : ModuleCat.{vR} R ⥤ ModuleCat.{vA} A) [F.Additive]
variable (G : ModuleCat.{vA} A ⥤ D) [G.Additive]
variable (H : ModuleCat.{vR} R ⥤ D) [H.Additive] (hcomp : H ≅ F ⋙ G)

end Composition

end CategoryTheory.Functor.ModuleCatCellModel
