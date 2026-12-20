/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Limit.BaseChange
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree.Stratification
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Degree-at-least loci of scheme morphisms

This file defines fibre-degree lower bounds and the corresponding open loci for flat, locally
finitely presented, separated, locally quasi-finite morphisms of schemes.
-/

/-!
## Fibre-degree filtrations of quasi-finite scheme morphisms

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

end

end

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S Z : Scheme.{u}}

/-- A scheme over a field has degree at least `d` if it contains a finite locally free open
subscheme whose rank is at least `d`. -/
def HasDegreeAtLeast {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (d : ℕ) : Prop :=
  ∃ (U : Z.Opens) (r : ℕ), IsFiniteLocallyFreeOfRank (U.ι ≫ p) r ∧ d ≤ r

namespace HasDegreeAtLeast

end HasDegreeAtLeast

/-- The set of target points whose residue-field fibres have degree at least `d`. -/
def degreeAtLeastLocus (f : X ⟶ S) (d : ℕ) : Set S :=
  {s | (f.fiberToSpecResidueField s).HasDegreeAtLeast d}

end Scheme.Hom
end AlgebraicGeometry
