/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Model
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Braiding
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Model
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Source
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-right views of the derived tensor bifunctor

The two-variable derived tensor has a canonical fixed-right view, but its source functor is
curried before localization.  This leaf records the comparison with the chosen-representative
source owner and packages the resulting functor as an explicit fixed-right model.  The concrete
functor and counit are public data; only the left-derived universal-property law remains a proof
field.
@stack 064M
@stack 0BYI
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]

namespace Right

/-- The homotopy quotient used for a fixed-right complex representative. -/
@[stacks 064M "fixed-right homotopy quotient"]
abbrev q : CochainComplex C ℤ ⥤ HomotopyCategory C (up ℤ) :=
  HomotopyCategory.quotient C (up ℤ)

/- The source is the fixed-right view of the curried two-variable source. -/
/-- Stacks 064M: the fixed-right source functor on a complex representative. -/
@[stacks 064M "fixed-right bifunctor source"]
noncomputable abbrev source (P : CochainComplex C ℤ) :
    HomotopyCategory C (up ℤ) ⥤ DerivedCategory C :=
  (Bifunctor.curriedSourceFunctor (C := C)).flip.obj (q.obj P)

/-- Stacks 064M: the fixed-right curry comparison for the homotopy tensor source. -/
@[stacks 064M "fixed-right source curry comparison"]
noncomputable def curryIso (P : CochainComplex C ℤ) :
    (Functor.curry.obj (Bifunctor.sourceFunctor (C := C))).flip.obj (q.obj P) ≅ source P :=
  eqToIso (congrArg (fun F => F.flip.obj (q.obj P))
    (Functor.curry_obj_uncurry_obj (Bifunctor.curriedSourceFunctor (C := C))))

/-- Stacks 064M: the canonical derived isomorphism from a chosen complex representative. -/
@[stacks 064M "fixed-right representative isomorphism"]
noncomputable abbrev repIso (E : DerivedCategory C) :
    DerivedCategory.Qh.obj (q.obj (DerivedCategory.Q.objPreimage E)) ≅ E :=
  DerivedTensor.Right.representativeIso E

/- The explicit-model namespace is the reusable core.  The declarations below do not require the
  choice-based `Bifunctor.Has` witness; they consume a concrete `Bifunctor.Model` instead. -/
namespace Model

/-- Stacks 064M: curry the localized functor of an explicit two-variable model. -/
@[stacks 064M "explicit fixed-right model source comparison"]
noncomputable def sourceIso (M : Bifunctor.Model (C := C)) (P : CochainComplex C ℤ) :
    (Functor.curry.obj (Bifunctor.localization (C := C) ⋙ M.functor)).flip.obj (q.obj P) ≅
      DerivedCategory.Qh ⋙ M.rightFunctor (DerivedCategory.Qh.obj (q.obj P)) :=
  ((flipFunctor _ _ _).mapIso
    (Functor.curryObjProdComp DerivedCategory.Qh DerivedCategory.Qh M.functor)).app (q.obj P)

/-- Stacks 064M: the fixed-right counit of an explicit two-variable model. -/
@[stacks 064M "explicit fixed-right model counit"]
noncomputable def counit (M : Bifunctor.Model (C := C)) (P : CochainComplex C ℤ) :
    DerivedCategory.Qh ⋙ M.rightFunctor (DerivedCategory.Qh.obj (q.obj P)) ⟶ source P :=
  (sourceIso M P).inv ≫
    (Functor.curry.map M.counit).flipApp (q.obj P) ≫
      (curryIso P).hom

/-- Stacks 064M: functoriality in the fixed right argument of an explicit model. -/
@[stacks 064M "explicit fixed-right representative isomorphism"]
noncomputable def rightRepIso (M : Bifunctor.Model (C := C)) (E : DerivedCategory C) :
    M.rightFunctor (DerivedCategory.Qh.obj (q.obj (DerivedCategory.Q.objPreimage E))) ≅
      M.rightFunctor E :=
  (Functor.curry.obj M.functor).flip.mapIso (repIso E)

end Model

/-- Stacks 064M: the canonical explicit model selected by `Bifunctor.Has`. -/
@[stacks 064M "canonical two-variable derived tensor model"]
noncomputable abbrev canonicalModel [Bifunctor.Has (C := C)] :
    Bifunctor.Model (C := C) where
  functor := Bifunctor.functor
  counit := Bifunctor.counit
  isLeftDerived := inferInstance

/-- Stacks 064M: the product-localization curry comparison for the canonical bifunctor. -/
@[stacks 064M "fixed-right localization curry comparison"]
noncomputable abbrev sourceIso (P : CochainComplex C ℤ) [Bifunctor.Has (C := C)] :
    (Functor.curry.obj (Bifunctor.localization (C := C) ⋙ Bifunctor.functor (C := C))).flip.obj
        (q.obj P) ≅
      DerivedCategory.Qh ⋙ Bifunctor.rightFunctor (DerivedCategory.Qh.obj (q.obj P)) :=
  Model.sourceIso (canonicalModel (C := C)) P

/-- Stacks 064M: the two-variable derived counit viewed at a fixed right representative. -/
@[stacks 064M "fixed-right bifunctor counit"]
noncomputable abbrev counit (P : CochainComplex C ℤ) [Bifunctor.Has (C := C)] :
    DerivedCategory.Qh ⋙ Bifunctor.rightFunctor (DerivedCategory.Qh.obj (q.obj P)) ⟶ source P :=
  Model.counit (canonicalModel (C := C)) P

/-- Stacks 064M: functoriality of the bifunctor in the fixed right argument. -/
@[stacks 064M "fixed-right representative functor isomorphism"]
noncomputable abbrev rightRepIso (E : DerivedCategory C) [Bifunctor.Has (C := C)] :
    Bifunctor.rightFunctor
        (DerivedCategory.Qh.obj (q.obj (DerivedCategory.Q.objPreimage E))) ≅
      Bifunctor.rightFunctor E :=
  Model.rightRepIso (canonicalModel (C := C)) E

section Symmetric

variable [SymmetricCategory C]

end Symmetric

end Right

end CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor
