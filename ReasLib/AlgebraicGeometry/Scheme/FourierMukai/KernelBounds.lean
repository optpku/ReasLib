/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Cohomological bounds for Fourier–Mukai kernels

This module defines three vanishing conditions on the cohomology sheaves of a
derived module. Cohomology can be confined to the central interval `[-m, m]`,
to its shift `[-m-n, m-n]` by `-n`, or to the union of the two intervals.
Each condition requires the cohomology sheaves in all other degrees to be zero.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

variable {k : Type u} [Field k]

/-- A derived module has cohomology only in `[-m, m] ∪ [-m-n, m-n]`. -/
def IsSupportedInIntervals
    {S : Scheme.{u}} (E : RingedSpace.ModuleDerived S.toRingedSpace)
    (m n : ℕ) : Prop :=
  ∀ i : ℤ,
    ¬ (((-(m : ℤ) ≤ i ∧ i ≤ (m : ℤ)) ∨
        (-(m : ℤ) - (n : ℤ) ≤ i ∧ i ≤ (m : ℤ) - (n : ℤ)))) →
      IsZero (cohomologySheaf E i)

/-- A derived module has no cohomology outside the central interval `[-m, m]`. -/
def IsSupportedInCentralInterval
    {S : Scheme.{u}} (E : RingedSpace.ModuleDerived S.toRingedSpace)
    (m : ℕ) : Prop :=
  ∀ i : ℤ, ¬ (-(m : ℤ) ≤ i ∧ i ≤ (m : ℤ)) →
    IsZero (cohomologySheaf E i)

/-- A derived module has no cohomology outside the shifted lower interval
`[-m-n, m-n]`. -/
def IsSupportedInLowerInterval
    {S : Scheme.{u}} (E : RingedSpace.ModuleDerived S.toRingedSpace)
    (m n : ℕ) : Prop :=
  ∀ i : ℤ, ¬ (-(m : ℤ) - (n : ℤ) ≤ i ∧ i ≤ (m : ℤ) - (n : ℤ)) →
    IsZero (cohomologySheaf E i)

end AlgebraicGeometry.Scheme.FourierMukai
