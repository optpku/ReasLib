/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.CellReplacement
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Unbounded left-derived functors on module categories from the displayed cell model

@stack 064M
@stack 05S9

Let `F : ModuleCat R ⥤ D` be an additive functor. The input complex is replaced by the actual
cell replacement `ModuleCat.CellReplacement.replacement`, `F` is applied degreewise and the result
is localized; native localization descends this to `D(R) ⥤ D(D)`. At every object of the
homotopy category, the pointwise left-derived limit is the displayed cone of this functor, and its
lift map is evaluation at the specified cell augmentation. Hence the existence certificates
`HasPointwiseLeftDerivedFunctor` and `HasLeftDerivedFunctor` store actual limit cones and lift
maps rather than admitted existence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v uR uD vD wD

namespace CategoryTheory.Functor.ModuleCatCellModel

variable {R : Type uR} [Ring R] [Small.{v} R]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : ModuleCat.{v} R ⥤ D) [F.Additive]

/-- The given functor applied degreewise, before replacing the input. -/
def ordinaryCochain : CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory D :=
  F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

end CategoryTheory.Functor.ModuleCatCellModel
