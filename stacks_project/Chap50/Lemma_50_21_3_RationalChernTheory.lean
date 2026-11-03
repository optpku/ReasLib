/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import Mathlib.Algebra.Field.ULift
public import stacks_project.Chap45.Proposition_45_12_4
public import stacks_project.Chap50.Lemma_50_21_1_DeRhamTheory
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u moduleUniverse

namespace AlgebraicGeometry.Scheme

/-- The full subcategory of qcqs schemes over the universe-lifted rational field. -/
def QcqsOverQ : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun X : SchemeOverField (ULift.{u} ℚ) ↦ IsQcqs X.left)

namespace QcqsOverQ

/-- The category structure inherited by qcqs schemes over `ℚ`. -/
instance category : Category.{u} QcqsOverQ.{u} :=
  inferInstanceAs (Category.{u} (ObjectProperty.FullSubcategory
    (fun X : SchemeOverField (ULift.{u} ℚ) ↦ IsQcqs X.left)))

/-- Regard a qcqs scheme over `ℚ` as an object of `QcqsOverQ`. -/
def of (X : SchemeOverField (ULift.{u} ℚ)) [IsQcqs X.left] : QcqsOverQ.{u} :=
  ⟨X, inferInstance⟩

/-- Every object of `QcqsOverQ` has a qcqs underlying scheme. -/
instance isQcqs (X : QcqsOverQ.{u}) : IsQcqs X.obj.left := X.property

/-- The forgetful functor from qcqs schemes over `ℚ` to schemes. -/
def toScheme : QcqsOverQ.{u} ⥤ Scheme.{u} :=
  ObjectProperty.ι (fun X : SchemeOverField (ULift.{u} ℚ) ↦ IsQcqs X.left) ⋙
    Over.forget _

end QcqsOverQ

namespace DeRham

namespace RationalChernTheory

end RationalChernTheory

end DeRham

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ChernClass.ChernCharacter

open Scheme Scheme.DeRham

end AlgebraicGeometry.ChernClass.ChernCharacter
