/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Factorization.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent

/-!
# Bounded-below derived categories with quasi-coherent cohomology

This module sets up the context for the bounded-below parts of `DerivedLQCohFbc`
and `DerivedQCoh` on algebraic stacks. Boundedness below imposes vanishing of
cohomology in all sufficiently negative degrees. The imports provide tools for
imposing cohomological conditions and comparing the resulting bounded-below
categories with their unbounded counterparts.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.ObjectProperty AlgebraicGeometry.GroupoidsOver
open DerivedCategory DerivedCategory.TStructure
open scoped Bicategory

noncomputable section

universe u

-- Local instance justification (defeq pin): the homotopy localization must use the Abelian and induced additive structures of the fppf module presentation in ModuleDerived.
attribute [local instance 2000] 
  Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms 

-- Local instance justification (defeq pin): ModuleDerived uses this standard localization through fppfModulesHasDerivedCategory, at the same module-category universe.
attribute [local instance 1900] HasDerivedCategory.standard

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.AlgebraicStack.DerivedLQCohFbc.Plus

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack.DerivedLQCohFbc.Plus

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.AlgebraicStack.DerivedQCoh.Plus

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack.DerivedQCoh.Plus
