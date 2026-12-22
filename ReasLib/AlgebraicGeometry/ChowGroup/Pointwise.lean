/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.AlgebraicGeometry.FunctionField
public import ReasLib.Algebra.KTheory.Milnor.DegreeOne
public import ReasLib.AlgebraicGeometry.CycleGroup.Pointwise
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Pointwise K₁ presentation of Chow groups

This file defines the primed product of degree-one Milnor K-groups of residue fields, the
boundary map sending a locally finite family to the corresponding sum of pushed-forward
principal cycles, and the resulting short complex with Chow groups.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Pointwise

variable {X : Scheme.{u}}

/-- The unrestricted product of degree-one Milnor K-groups of residue fields of
points of dimension `k`. -/
abbrev degreeOneCoefficients (d : X → ℤ) (k : ℤ) : Type u :=
  (x : {x : X // d x = k}) → MilnorK.Group 1 (X.residueField x.1)

/-- A family of `K₁ᴹ` coefficients is locally finite when every quasi-compact open of `X`
meets only finitely many nonzero terms. -/
def IsLocallyFinite {d : X → ℤ} {k : ℤ} (n : degreeOneCoefficients d k) : Prop :=
  ∀ U : X.Opens, IsCompact (U : Set X) → {x | x.1 ∈ U ∧ n x ≠ 0}.Finite

variable [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

end AlgebraicGeometry.ChowGroup.Pointwise
