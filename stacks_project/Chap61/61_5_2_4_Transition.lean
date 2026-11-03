/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WLocalHull.Transition

/-!
# Vanishing-pattern stage transitions

For finite `E₁ ⊆ E₂ ⊆ A`, the canonical stage map `A_{E₁} → A_{E₂}` induces an
affine scheme morphism `X_{E₂} ⟶ X_{E₁}` which sends `Z_{E₂}` into `Z_{E₁}`.
-/

@[expose] public section

open AlgebraicGeometry Algebra.WLocalHull CategoryTheory

universe u

#check (Algebra.WLocalHull.spectrumMap :
  ∀ {A : Type u} [CommRing A] {E₁ E₂ : Finset A}, E₁ ⊆ E₂ →
    (spectrum A E₂ ⟶ spectrum A E₁))

