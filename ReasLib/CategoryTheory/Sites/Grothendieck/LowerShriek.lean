/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialTopos

/-!
# Fiber restriction, lower shriek, and component comparisons
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u v w

open Functor

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))

/-- Restriction of sheaves along the degree-`n` fiber inclusion, i.e. `F ↦ F_n`. -/
abbrev fiberRestrict (A : Type (w + 1)) [Category.{w} A] (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)] :
    Sheaf (topology F J) A ⥤ Sheaf ((J (op n)).toGrothendieck) A :=
  (ι F (op n)).sheafPushforwardContinuous A (J (op n)).toGrothendieck (topology F J)

/-- Type-valued lower shriek `g^{Sh}_{n!}` along the degree-`n` fiber inclusion. -/
abbrev fiberSheafLowerShriek (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P] :
    Sheaf ((J (op n)).toGrothendieck) (Type w) ⥤ Sheaf (topology F J) (Type w) :=
  (ι F (op n)).sheafPullback (Type w) (J (op n)).toGrothendieck (topology F J)

/-- Abelian lower shriek `g_{n!}` along the degree-`n` fiber inclusion. -/
abbrev fiberAbelianLowerShriek (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}, (ι F (op n)).op.HasLeftKanExtension P] :
    Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w} ⥤
      Sheaf (topology F J) AddCommGrpCat.{w} :=
  (ι F (op n)).sheafPullback AddCommGrpCat.{w} (J (op n)).toGrothendieck (topology F J)

/-- Type-valued lower shriek is left adjoint to restriction along `ι F (op n)`. -/
def fiberSheafLowerShriek_adjunction (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P] :
    fiberSheafLowerShriek F J n ⊣ fiberRestrict F J (Type w) n :=
  (ι F (op n)).sheafAdjunctionContinuous (Type w)
    (J (op n)).toGrothendieck (topology F J)

/-- Abelian lower shriek is left adjoint to restriction along `ι F (op n)`. -/
def fiberAbelianLowerShriek_adjunction (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}, (ι F (op n)).op.HasLeftKanExtension P] :
    fiberAbelianLowerShriek F J n ⊣ fiberRestrict F J AddCommGrpCat.{w} n :=
  (ι F (op n)).sheafAdjunctionContinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck (topology F J)

variable [IsFiberwiseSite F J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Grothendieck
