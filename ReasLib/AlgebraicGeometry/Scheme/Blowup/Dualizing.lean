/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import ReasLib.AlgebraicGeometry.RationalSingularity.DualizingTrace
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalFiber
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.TwistingSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections

/-!
# Dualizing complexes and cohomology for blowups

This module re-exports the dualizing-complex tools used for rational
singularities and proper curves, together with the cohomology of scheme
modules over the global section ring. It also brings in the exceptional-fibre
theory and the twisting sheaves given by powers of the exceptional ideal.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open RingedSpace.Module.Derived

noncomputable section

universe u

open IsRationalSingularity

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
