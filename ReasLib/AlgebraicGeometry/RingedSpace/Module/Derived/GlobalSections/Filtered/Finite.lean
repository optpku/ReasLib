/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.BoundedBelow
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence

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
    (K : CochainComplex.Plus (DecreasingFilteredObject.Finite.category X.Modules)) (p : ℤ) :
    CochainComplex.Plus X.Modules :=
  CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.gradedPieceComplex K p

/-- The bounded-below complex obtained by forgetting the finite filtration. -/
@[stacks 0BKL "underlying bounded-below complex of a finite filtered complex"]
noncomputable abbrev underlyingComplex (X : RingedSpace.{u})
    (K : CochainComplex.Plus (DecreasingFilteredObject.Finite.category X.Modules)) :
    CochainComplex.Plus X.Modules :=
  CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.underlyingComplex K

/-- The cochain map on graded pieces induced by a map of finite filtered complexes. -/
@[stacks 0BKL "map on a finite filtered graded piece"]
noncomputable abbrev gradedPieceComplexMap {X : RingedSpace.{u}}
    {K L : CochainComplex.Plus (DecreasingFilteredObject.Finite.category X.Modules)} (f : K ⟶ L)
    (p : ℤ) : gradedPieceComplex X K p ⟶ gradedPieceComplex X L p :=
  CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.gradedPieceComplexMap f p

/-- The cochain map obtained by forgetting the filtration on a map of finite filtered complexes. -/
@[stacks 0BKL "map on an underlying finite filtered complex"]
noncomputable abbrev underlyingComplexMap {X : RingedSpace.{u}}
    {K L : CochainComplex.Plus (DecreasingFilteredObject.Finite.category X.Modules)} (f : K ⟶ L) :
    underlyingComplex X K ⟶ underlyingComplex X L :=
  CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.underlyingComplexMap f

namespace Realization

namespace Map

end Map

end Realization

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Finite
