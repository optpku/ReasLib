/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek

/-!
# Alternating-face complex of `g_{n!} ℤ` on a fiberwise simplicial site

The simplicial abelian sheaf `n ↦ g_{n!} ℤ` on the total Grothendieck
construction of a fiberwise simplicial site, its augmentation to the constant
integer sheaf, and its associated alternating-face chain complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [∀ n, (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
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

/-- The constant sheaf with value `ULift ℤ` on the degree-`n` fiber. -/
abbrev fiberConstantInteger (n : SimplexCategory) :
    Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w} :=
  constantIntegerSheaf (J (op n)).toGrothendieck

/-- Identification of the pullback of a constant integer presheaf along `u_φ` with
the constant integer sheaf on the target fiber. -/
def fiberFace_constCompIso {n m : SimplexCategory} (φ : n ⟶ m) :
    (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        ((Functor.const ((F.obj (op n))ᵒᵖ)).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ≅
    fiberConstantInteger F J m :=
  (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).mapIso
    ((constCompWhiskeringLeftIso (F.obj (op m))ᵒᵖ (F.map φ.op).toFunctor.op).app
      (AddCommGrpCat.of (ULift.{w} ℤ)))

/-- The sheafification unit induces a map from the sheafified pulled-back constant
presheaf to the cocontinuous pullback of the constant integer sheaf. -/
def fiberFace_unitWhisker {n m : SimplexCategory} (φ : n ⟶ m) :
    (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        ((Functor.const ((F.obj (op n))ᵒᵖ)).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ⟶
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
      (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj
      (fiberConstantInteger F J n) :=
  (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).map
    (whiskerLeft (F.map φ.op).toFunctor.op
      ((sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).unit.app
        ((Functor.const ((F.obj (op n))ᵒᵖ)).obj (AddCommGrpCat.of (ULift.{w} ℤ)))))

/-- The comparison `ℤ_m ⟶ f_φ⁻¹ ℤ_n` of constant integer sheaves along a fiberwise
simplex operator. -/
def fiberFacePullback_constantInteger_inv {n m : SimplexCategory} (φ : n ⟶ m) :
    fiberConstantInteger F J m ⟶
      ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj
        (fiberConstantInteger F J n) :=
  (fiberFace_constCompIso F J φ).inv ≫ fiberFace_unitWhisker F J φ

/-- The comparison `ℤ_n ⟶ g_n⁻¹ ℤ` of constant integer sheaves along `ι F (op n)`. -/
def fiberInclusion_constantInteger_hom (n : SimplexCategory) :
    fiberConstantInteger F J n ⟶
      (fiberRestrict F J AddCommGrpCat.{w} n).obj
        (constantIntegerSheaf (topology F J)) :=
  ((sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).homEquiv
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ)))
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj
        (constantIntegerSheaf (topology F J)))).symm
    ((constCompWhiskeringLeftIso (F.obj (op n))ᵒᵖ (ι F (op n)).op).inv.app
      (AddCommGrpCat.of (ULift.{w} ℤ)) ≫
      whiskerLeft (ι F (op n)).op
        ((sheafificationAdjunction (topology F J) AddCommGrpCat.{w}).unit.app
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ)))))

variable [HasSheafify (topology F J) AddCommGrpCat.{w}]

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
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

