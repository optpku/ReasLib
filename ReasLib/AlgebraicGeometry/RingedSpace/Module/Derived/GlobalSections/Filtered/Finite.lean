/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.BoundedBelow
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Map
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Stage
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.StrictReplacement
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.QuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Below
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison
public import ReasLib.CategoryTheory.DisplayedCategory.Functor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.PointwiseValue
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Targets.Complex
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# Finite-filtered derived global sections

This file specializes the bounded-below finite-filtered right-derived spectral-sequence API to
global sections of modules on a ringed space.  The strict filtered-injective resolution remains
part of the realization, so morphisms and independence of choices are available without rebuilding
local instances or choosing anonymous representatives downstream.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Finite

/-- The bounded-below complex underlying the `p`-th graded piece of a finite filtered complex of
`𝒪_X`-modules. -/
@[stacks 0BKL "graded piece of a bounded-below finite filtered complex"]
noncomputable abbrev gradedPieceComplex (X : RingedSpace.{u})
    (K : CochainComplex.Plus (FilteredObject.Finite X.Modules ℤᵒᵖ)) (p : ℤ) :
    CochainComplex.Plus X.Modules :=
  CategoryTheory.FilteredObject.Finite.RightDerived.SpectralSequence.gradedPieceComplex K p

/-- The bounded-below complex obtained by forgetting the finite filtration. -/
@[stacks 0BKL "underlying bounded-below complex of a finite filtered complex"]
noncomputable abbrev underlyingComplex (X : RingedSpace.{u})
    (K : CochainComplex.Plus (FilteredObject.Finite X.Modules ℤᵒᵖ)) :
    CochainComplex.Plus X.Modules :=
  CategoryTheory.FilteredObject.Finite.RightDerived.SpectralSequence.underlyingComplex K

/-- The cochain map on graded pieces induced by a map of finite filtered complexes. -/
@[stacks 0BKL "map on a finite filtered graded piece"]
noncomputable abbrev gradedPieceComplexMap {X : RingedSpace.{u}}
    {K L : CochainComplex.Plus (FilteredObject.Finite X.Modules ℤᵒᵖ)} (f : K ⟶ L)
    (p : ℤ) : gradedPieceComplex X K p ⟶ gradedPieceComplex X L p :=
  CategoryTheory.FilteredObject.Finite.RightDerived.SpectralSequence.gradedPieceComplexMap f p

/-- The cochain map obtained by forgetting the filtration on a map of finite filtered complexes. -/
@[stacks 0BKL "map on an underlying finite filtered complex"]
noncomputable abbrev underlyingComplexMap {X : RingedSpace.{u}}
    {K L : CochainComplex.Plus (FilteredObject.Finite X.Modules ℤᵒᵖ)} (f : K ⟶ L) :
    underlyingComplex X K ⟶ underlyingComplex X L :=
  CategoryTheory.FilteredObject.Finite.RightDerived.SpectralSequence.underlyingComplexMap f

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Finite
