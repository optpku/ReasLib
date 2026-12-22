/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Equality
public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bicategorical packaging of based equivalences

This module relates same-universe `BasedFunctor.IsEquivalence` data to canonical bicategorical
equivalences in `Cat/C`.
-/

@[expose] public section

namespace CategoryTheory

open BasedCategory
open BasedFunctor
open BasedNatTrans
open Bicategory
open scoped Bicategory

universe u v uS uX uY vS vX vY

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}

section SameUniverse

variable {X : BasedCategory.{vS, uS} C} {Y : BasedCategory.{vS, uS} C}

namespace QuasiInverse

variable {F : X ⥤ᵇ Y}

/-- Package explicit based quasi-inverse data as a bicategorical equivalence while retaining the
supplied unit. The counit is canonically adjusted by `Bicategory.adjointifyCounit`.

Use this variant when subsequent calculations are expressed in terms of the chosen unit. The
default `QuasiInverse.toEquivalence` instead retains the chosen counit, which is the more useful
orientation for the project's fibered-category equivalence API. -/
noncomputable def toEquivalencePreservingUnit (e : QuasiInverse F) : X ≌ Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit e.unitIso e.counitIso

/- Proof strategy: unfold `toEquivalence`; the hom projection of
`Bicategory.Equivalence.mkOfAdjointifyUnit` is definitionally the supplied functor `F`. -/

/- Proof strategy: unfold `toEquivalence`; its inverse projection is definitionally
the `QuasiInverse.inverse` supplied to `mkOfAdjointifyUnit`. -/

/-- The forward morphism of the unit-preserving bicategorical equivalence is the original based
functor. -/
@[simp]
theorem toEquivalencePreservingUnit.hom (e : QuasiInverse F) :
    e.toEquivalencePreservingUnit.hom = F := rfl

/-- The inverse morphism of the unit-preserving bicategorical equivalence is the supplied based
quasi-inverse. -/
@[simp]
theorem toEquivalencePreservingUnit.inv (e : QuasiInverse F) :
    e.toEquivalencePreservingUnit.inv = e.inverse := rfl

/-- The unit of the unit-preserving bicategorical equivalence is the supplied unit candidate. -/
@[simp]
theorem toEquivalencePreservingUnit.unit (e : QuasiInverse F) :
    e.toEquivalencePreservingUnit.unit = e.unitIso := rfl

/-- The counit of the unit-preserving bicategorical equivalence is the canonical adjustment of
the supplied counit against the supplied unit. -/
@[simp]
theorem toEquivalencePreservingUnit.counit (e : QuasiInverse F) :
    e.toEquivalencePreservingUnit.counit =
      Bicategory.adjointifyCounit e.unitIso e.counitIso := rfl

end QuasiInverse

/- Proof strategy: unfold `BasedFunctor.asEquivalence` and apply
`QuasiInverse.toEquivalence.hom`. -/

/- Proof strategy: unfold `BasedFunctor.asEquivalence`, `BasedFunctor.inv`, and use
`QuasiInverse.toEquivalence.inv`. -/

/-- The forward `1`-morphism of a bicategorical equivalence is an equivalence over the base. -/
theorem hom.isEquivalence (e : X ≌ Y) :
    e.hom.IsEquivalence :=
  ⟨⟨{ inverse := e.inv, unitIso := e.unit, counitIso := e.counit }⟩⟩
/- Package `e.inv`, `e.unit`, and `e.counit` directly as the nonempty quasi-inverse witness. -/

/-- In one fixed based-category bicategory, `F.IsEquivalence` is equivalent to occurrence as the
forward morphism of a bicategorical equivalence. -/
theorem isEquivalence_iff_exists_equivalence (F : X ⥤ᵇ Y) :
    F.IsEquivalence ↔ ∃ e : X ≌ Y, e.hom = F := by
  constructor
  · intro h
    exact ⟨(F.asQuasiInverseOf h).toEquivalencePreservingUnit, rfl⟩
  · rintro ⟨e, rfl⟩
    exact hom.isEquivalence e
/- The forward witness uses mathlib's unit-preserving adjointification; the reverse direction
forgets the triangle identity through `hom.isEquivalence`. -/

/-- Typeclass bridge from a bicategorical equivalence to the property carried by its forward
`1`-morphism. -/
instance homIsEquivalence (e : X ≌ Y) :
    e.hom.IsEquivalence := hom.isEquivalence e

/-- Typeclass bridge from a bicategorical equivalence to the property carried by its inverse
`1`-morphism. -/
instance invIsEquivalence (e : X ≌ Y) :
    e.inv.IsEquivalence :=
  ⟨⟨{ inverse := e.hom, unitIso := e.counit.symm, counitIso := e.unit.symm }⟩⟩

end SameUniverse

end BasedFunctor

end CategoryTheory
