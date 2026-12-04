/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.CohomologyComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Transport

/-!
# Cohomology and duality for projection formula comparisons

This module re-exports the cohomology boundary map of a derived-valued
delta functor, which sends degree $i$ on the last term of a short exact
sequence to degree $i+1$ on the first. It also exposes quasi-coherent
coefficients, closed monoidal duality for perfect complexes, and transport
of delta-functor structures along natural isomorphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalClosed
open DerivedTensor.Right.Monoidal
open RingedSite.Hom
open RingedSpace.Module.Derived
open RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace ProjectionFormula

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [IsNoetherian S] [LocallyOfFiniteType f]
variable (E : RingedSpace.ModuleDerived X.toRingedSpace)

variable (G : CochainComplex X.Modules ℤ)
variable (hG_bounded : CochainComplex.bounded X.Modules G)
variable [∀ n : ℤ, (G.X n).IsCoherent]

variable [∀ n : ℤ, Scheme.Modules.HasProperSupportOver f
  (RingedSpace.ModuleDerived.cohomologySheaf (DerivedCategory.Q.obj G) n)]

omit hG_bounded

include hG_bounded

end ProjectionFormula
end ModuleDerived
end Scheme
end AlgebraicGeometry
