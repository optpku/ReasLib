/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap45.Proposition_45_12_1
public import stacks_project.Chap50.Lemma_50_3_4
public import stacks_project.Chap50.Lemma_50_4_1_CupProduct
public import stacks_project.Chap50.Lemma_50_9_1
public import stacks_project.Chap50.Remark_50_4_3_ClassAction
public import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u moduleUniverse

namespace AlgebraicGeometry.Scheme

/-- A scheme is qcqs when its underlying space is quasi-compact and quasi-separated. -/
class IsQcqs (X : Scheme.{u}) : Prop extends CompactSpace X, QuasiSeparatedSpace X

/-- The full subcategory of quasi-compact and quasi-separated schemes. -/
def Qcqs : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : Scheme.{u} ↦ IsQcqs X)

namespace Qcqs

/-- The category structure inherited by the full subcategory of qcqs schemes. -/
instance category : Category.{u} Qcqs.{u} :=
  inferInstanceAs
    (Category.{u} (ObjectProperty.FullSubcategory (fun X : Scheme.{u} ↦ IsQcqs X)))

/-- Regard a scheme with its canonical qcqs properties as an object of `Scheme.Qcqs`. -/
def of (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] : Qcqs.{u} :=
  ⟨X, IsQcqs.mk⟩

/-- Every object of `Scheme.Qcqs` carries its defining qcqs property. -/
instance (X : Qcqs.{u}) : IsQcqs X.obj := X.property

/-- The inclusion of qcqs schemes into all schemes. -/
def toScheme : Qcqs.{u} ⥤ Scheme.{u} :=
  ObjectProperty.ι (fun X : Scheme.{u} ↦ IsQcqs X)

end Qcqs

namespace DeRham

/-- The canonical structure morphism from a scheme to the universe-lifted model of `Spec ℤ`. -/
noncomputable def absoluteBase (X : Scheme.{u}) :
    X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  specULiftZIsTerminal.from X

namespace ChernTheory

end ChernTheory

end DeRham

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ChernClass.TotalChernClass

open Scheme Scheme.DeRham

namespace DeRhamRule

end DeRhamRule

end AlgebraicGeometry.ChernClass.TotalChernClass
