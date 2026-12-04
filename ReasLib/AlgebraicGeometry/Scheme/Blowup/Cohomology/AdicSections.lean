/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.QuotientTwist

/-!
# Transition maps for tensor products with ideal powers

Let `I` be an ideal of `A` and `M` an `A ⧸ I ^ n`-module. For `r ≤ q`,
`adicTensorInclusion` tensors the inclusion of `I ^ q` into `I ^ r` with the
identity on `M`, viewed as an `A`-module via the quotient map. This gives the
transition on the tensor sources used in comparing adic sections of blowup
twists.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

/-- The tensor source transitions by inclusion of the larger ideal power,
leaving the coefficient module unchanged. -/
noncomputable def adicTensorInclusion
    {A : Type u} [CommRing A] (I : Ideal A)
    {n : ℕ} (M : ModuleCat (A ⧸ I ^ n)) (q r : ℕ) (h : r ≤ q) :
    (ModuleCat.of A ↥(I ^ q) ⊗
        (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ n))).obj M) ⟶
      (ModuleCat.of A ↥(I ^ r) ⊗
        (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ n))).obj M) :=
  ModuleCat.ofHom (Submodule.inclusion (Ideal.pow_le_pow_right h)) ⊗ₘ 𝟙 _

end AlgebraicGeometry.IsBlowup
