/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Cohomology.FiniteFreeLocus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Derived.FiniteFree
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for eta flattening on divisor charts

This module re-exports the divisor-chart imports, derived pullback, and the interfaces for
finite-free cohomology of perfect complexes and of the derived eta functor. It also brings
together ideal subobjects, factorization through their closed subschemes, and morphisms of
finite presentation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.ModuleDerived

open RingedSpace.ModuleDerived.Cohomology
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTriple

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IsGoodTriple
