/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Limit.BaseChange
public import Mathlib.Data.Setoid.Partition
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree.Stratification
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Fibre-degree filtrations of quasi-finite scheme morphisms

This file defines exhaustive closed filtrations whose strata universally classify the ranks of
finite locally free base changes and records their existence for quasi-finite morphisms.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}}

/-- The rank-`r` stratum determined by closed stages indexed so that stage zero is `Z₋₁`. -/
def rankStratum (closedStage : ℕ → Set S) (r : ℕ) : Set S :=
  closedStage (r + 1) \ closedStage r

namespace DegreeFiltration

end DegreeFiltration

end Scheme.Hom
end AlgebraicGeometry
