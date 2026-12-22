/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.Prod
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.At
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison.Natural
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.InternalHom
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative RHom across extension and restriction of scalars

@stack 0E1W

This file specializes the internal-Hom comparison for a monoidal adjunction to
derived extension and restriction of scalars.  It keeps the tensor comparison
and the two coherent canonical-`RHom` presentations explicit.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.Restriction

variable {R S : Type u} [CommRing R] [CommRing S]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} R))]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} S))]

/-- The canonical derived restriction functor used by the relative `RHom` comparison. -/
@[stacks 0E1W "derived restriction functor for relative RHom"]
noncomputable abbrev restriction (σ : R →+* S) :=
  ModuleCat.derivedRestrictionOfScalars.{u} σ

end CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.Restriction
