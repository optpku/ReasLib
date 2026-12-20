/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import ReasLib.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Module.FinitePresentation.TensorProduct

/-!
# Filtered presentations for monoidal extensions

`ModuleCat.FpFilteredPresentation` packages a small filtered diagram of finitely
presented modules together with a colimit presentation of a given module. The construction
`ModuleCat.fpFilteredPresentation` chooses such data over a commutative ring, and
`ModuleCat.FpFilteredPresentation.asFp` views a stage as an object of the finitely
presented full subcategory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal CategoryTheory.MonoidalCategory

universe u v

namespace ModuleCat

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

/-- A chosen filtered-colimit presentation of a module by finitely presented
modules. -/
structure FpFilteredPresentation (X : ModuleCat.{max u v} A) where
  J : Type (max u v)
  category : SmallCategory J
  filtered : IsFiltered J
  pres : @ColimitPresentation (ModuleCat.{max u v} A) inferInstance J category X
  prop_diag_obj :
    ∀ j, isFinitePresentation.{u, max u v} A
      ((@ColimitPresentation.diag (ModuleCat.{max u v} A) inferInstance J category X
          pres).obj j)

/-- Pack an existential filtered presentation by finitely presented modules into
explicit presentation data. -/
noncomputable def FpFilteredPresentation.ofExists {X : ModuleCat.{max u v} A}
    (J : Type (max u v)) [SmallCategory J] [IsFiltered J]
    (h : ∃ (pres : ColimitPresentation J X),
      ∀ j, isFinitePresentation.{u, max u v} A (pres.diag.obj j)) :
    FpFilteredPresentation.{u, v} X :=
  ⟨J, ‹SmallCategory J›, ‹IsFiltered J›, Classical.choose h, Classical.choose_spec h⟩

/-- Choose finitely presented filtered-colimit presentation data supplied by
the finite-presentation generation theorem. -/
noncomputable def fpFilteredPresentation (X : ModuleCat.{max u v} A) :
    FpFilteredPresentation.{u, v} X :=
  let h := @isFinitePresentation_ind.{u, max u v} A _ X
  let J := Classical.choose h
  let h₁ := Classical.choose_spec h
  let cat : SmallCategory J := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let filt : IsFiltered J := Classical.choose h₂
  let h₃ := Classical.choose_spec h₂
  @FpFilteredPresentation.ofExists A _ X J cat filt h₃

/-- Reinterpret a stage of an explicit finitely presented filtered presentation
as an object of the finitely presented full subcategory. -/
def FpFilteredPresentation.asFp {X : ModuleCat.{max u v} A}
    (p : FpFilteredPresentation.{u, v} X) (j : p.J) :
    (isFinitePresentation.{u, max u v} A).FullSubcategory :=
  @asFpCore X p.J p.category p.filtered p.pres p.prop_diag_obj j
where
  /-- Package one finitely presented stage as a full-subcategory object. -/
  asFpCore {X : ModuleCat.{max u v} A} (J : Type (max u v))
      [SmallCategory J] [IsFiltered J] (pres : ColimitPresentation J X)
      (prop : ∀ j, isFinitePresentation.{u, max u v} A (pres.diag.obj j))
      (j : J) : (isFinitePresentation.{u, max u v} A).FullSubcategory :=
    ⟨pres.diag.obj j, prop j⟩

end ModuleCat
