/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.ModuleDescent.Abelian
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.CartesianDescent

/-!
# Abelian cartesian modules and exactness of their inclusion

Flatness of the two degree-one cofaces makes cartesian modules an abelian category.
It does not universally imply exactness of their inclusion into all module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped Simplicial
open RingedSite
open CategoryTheory.SimplicialSites
open CategoryTheory.SimplicialSites.Module

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites.Module

section OfIsFlatDelta01

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram.{u, v, w} C J]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]

variable [HasSheafify ((J ⦋0⦌).toGrothendieck) AddCommGrpCat.{w}]
variable [((J ⦋0⦌).toGrothendieck).WEqualsLocallyBijective AddCommGrpCat.{w}]

end OfIsFlatDelta01

end CategoryTheory.SimplicialSites.Module

