/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Submodule.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.DerivedBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.TwistingSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback

@[expose] public section

/-!
# Transition maps for tensor products with ideal powers

Let `I` be an ideal of `A` and `M` an `A ⧸ I ^ n`-module. For `r ≤ q`,
`adicTensorInclusion` tensors the inclusion of `I ^ q` into `I ^ r` with the
identity on `M`, viewed as an `A`-module via the quotient map. This gives the
transition on the tensor sources used in comparing adic sections of blowup
twists.
-/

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
