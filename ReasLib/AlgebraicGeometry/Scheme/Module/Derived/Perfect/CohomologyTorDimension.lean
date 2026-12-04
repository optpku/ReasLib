/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Truncation.Step
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic

/-!
# Cohomology and Tor dimension of perfect complexes

This module gathers the definitions used to study cohomology and Tor amplitude
on schemes. Its exports include bounded complexes of finite locally free
sheaves, successive cochain truncations, and the cohomology and Tor-dimension
interfaces for derived modules on ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
