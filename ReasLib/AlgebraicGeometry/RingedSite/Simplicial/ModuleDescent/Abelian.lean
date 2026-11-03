/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.ModuleDescent
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Flat

/-!
# Abelian structure on module face-descent data

When the two degree-one coface pullbacks are exact, face-descent data form an abelian
category. Additive operations, kernels, and cokernels are defined on the underlying
degree-zero modules.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open RingedSite

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites.Module

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [instWeakSheafify : ∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [instLeftKan : ∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [instMorphismDiagram : IsMorphismDiagram.{u, v, w} C J]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]

include instMorphismDiagram instWeakSheafify instLeftKan

namespace FaceDescent

variable {C J O}

end FaceDescent

variable [instSheafifyAddCommGrp : HasSheafify ((J ⦋0⦌).toGrothendieck) AddCommGrpCat.{w}]
variable [instLocallyBijectiveAddCommGrp :
    ((J ⦋0⦌).toGrothendieck).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace FaceDescent

variable {C J O}

end FaceDescent

end CategoryTheory.SimplicialSites.Module

