/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-colimit category homology

This leaf owns category homology as the left derived functors of colimit and its functorial maps.
It does not import the explicit bar construction; clients needing the comparison import
`CategoryHomology.Computation`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v u' v' u'' v'' w

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{v} C]

section Basic

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- Example 21.39.1: category homology is the left-derived colimit of an additive presheaf. -/
@[stacks 08PF "category homology as a derived colimit"]
abbrev categoryHomology (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    AddCommGrpCat.{w} :=
  ((colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).leftDerived n).obj ℱ

/-- The degree-`n` derived-colimit homology functor in the coefficient presheaf. -/
@[stacks 08PF "derived category homology coefficient functor"]
noncomputable abbrev coefficientFunctor (n : ℕ) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} :=
  (colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).leftDerived n

end Basic

section Functoriality

variable {C' : Type u'} [Category.{v'} C']

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasColimitsOfShape C'ᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]
variable [HasProjectiveResolutions (C'ᵒᵖ ⥤ AddCommGrpCat.{w})]

variable (u : C' ⥤ C)
variable [((Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ
  AddCommGrpCat.{w}).obj u.op).PreservesProjectiveObjects]

/-- The canonical left-derived comparison for precomposition with `u.op`. -/
@[stacks 08PH "category homology precomposition left-derived comparison"]
noncomputable abbrev precompLeftDerivedIso
    (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    categoryHomology ((Functor.presheafInverseImage u AddCommGrpCat.{w}).obj ℱ) n ≅
      (((Functor.presheafInverseImage u AddCommGrpCat.{w}) ⋙
          (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})).leftDerived
        n).obj ℱ :=
  (((Functor.presheafInverseImage u AddCommGrpCat.{w}).mapProjectiveResolution
        (projectiveResolution ℱ)).isoLeftDerivedObj
      (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}) n) ≪≫
    ((projectiveResolution ℱ).isoLeftDerivedObj
      ((Functor.presheafInverseImage u AddCommGrpCat.{w}) ⋙
        (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})) n).symm

end Functoriality

section Laws

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

variable {C' : Type u'} [Category.{v'} C']
variable {C'' : Type u''} [Category.{v''} C'']
variable [HasColimitsOfShape C'ᵒᵖ AddCommGrpCat.{w}]
variable [HasColimitsOfShape C''ᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (C'ᵒᵖ ⥤ AddCommGrpCat.{w})]
variable [HasProjectiveResolutions (C''ᵒᵖ ⥤ AddCommGrpCat.{w})]

end Laws

end CategoryTheory.CategoryHomology
