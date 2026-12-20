/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.FormulaMap
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Conditions
public import ReasLib.AlgebraicGeometry.BivariantClass.OpenRestriction.Completion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Pullback and fiber ranks of cochain complexes

This module provides two constructions for Chern class calculations on
integer-indexed cochain complexes of scheme modules. `pullbackComplex`
applies pullback to each term and differential. `rankProfile` records at a
point the dimension of the fiber of the term in each cohomological degree.
-/

@[expose] public section

open CategoryTheory ComplexShape TopologicalSpace
open scoped BigOperators DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Complex

/-- Termwise pullback of a cochain complex of scheme modules. -/
noncomputable def pullbackComplex {X Y : Scheme.{u}} (g : Y ⟶ X)
    (K : CochainComplex X.Modules ℤ) : CochainComplex Y.Modules ℤ :=
  ((Scheme.Modules.pullback g).mapHomologicalComplex (up ℤ)).obj K

/-- The pointwise sequence of fiber ranks of the terms of a complex. -/
noncomputable def rankProfile {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ)
    (x : X) : ℤ → ℕ :=
  fun n ↦ Scheme.Modules.fiberFinrank (K.X n) x

end AlgebraicGeometry.ChernClass.Complex
