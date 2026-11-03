/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.CartesianAbelian

/-!
# Remark 85.12.7 (Warning)

If only the two 1-cofaces `f_{δ 1}` and `f_{δ 0}` are flat, cartesian `O`-modules
form an abelian category by Lemma 85.12.5, but need not be a Serre subcategory of
`Mod(O)`: the inclusion need not be exact, unlike the all-coface case of Lemma 85.12.6.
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

/- Remark 85.12.7 (Warning)
The two flat degree-one cofaces do not ensure exactness of the inclusion of cartesian
modules, even though cartesian modules form an abelian category. -/

end CategoryTheory.SimplicialSites.Module
