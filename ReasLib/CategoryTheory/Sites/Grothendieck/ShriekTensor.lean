/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Grothendieck.Cartesian
public import ReasLib.CategoryTheory.Sites.AbelianTensor
public import ReasLib.CategoryTheory.Sites.Monoidal.Continuous
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction

/-!
# Tensor products and adjunctions on simplicial sites

This module re-exports cartesian sheaf constructions for the Grothendieck construction
of a simplicial site and tensor products of abelian sheaves. It also exposes the strong
monoidal structure on continuous inverse image for monoidal structures induced by
sheafification, together with adjunctions for derived categories.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck.AbelianDerived

variable (C : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [IsFiberwiseSite C J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology C J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasSheafify (topology C J) (Type w)]
variable [∀ n, ∀ P : (C.obj (op n))ᵒᵖ ⥤ Type w,
    (ι C (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (C.obj (op n))ᵒᵖ ⥤ Type w,
    (ι C (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj (op n))ᵒᵖ ⥤ Type w),
    ((C.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology C J) AddCommGrpCat.{w}]
variable [HasSheafify (topology C J) AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (C.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι C (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (C.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι C (op n)).op.HasPointwiseLeftKanExtension P]
variable [∀ n, ∀ P : (C.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι C (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Grothendieck.AbelianDerived
