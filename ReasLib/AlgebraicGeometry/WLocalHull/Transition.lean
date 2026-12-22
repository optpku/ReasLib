/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import ReasLib.Algebra.WLocalHull.WLocalization
public import ReasLib.AlgebraicGeometry.WLocalHull.Stage

/-!
# Transitions of finite vanishing-pattern spectra

Refinement of finite subsets induces contravariant morphisms of stage spectra
preserving their distinguished closed loci.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Algebra.WLocalHull

variable {A : Type u} [CommRing A]

/-- The affine scheme morphism induced by the canonical algebra transition
associated to refinement of finite subsets. -/
@[stacks 0972]
noncomputable def spectrumMap {E₁ E₂ : Finset A} (h : E₁ ⊆ E₂) :
    spectrum A E₂ ⟶ spectrum A E₁ :=
  Spec.map (CommRingCat.ofHom (stageMap A h))

/-- The scheme transition is the spectrum map of the finite-stage ring transition. -/
theorem spectrumMap_eq {E₁ E₂ : Finset A} (h : E₁ ⊆ E₂) :
    spectrumMap h = Spec.map (CommRingCat.ofHom (stageMap A h)) :=
  rfl

end Algebra.WLocalHull
