/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Comparison

/-!
# Restriction of relative cycles to an open of the source

Families of fibre cycles and relative cycles restrict to an open over the same
base. Restriction is bijective when each fibre complement has dimension less
than the degree of the cycles.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Function Set

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/-- Every complement of the fibre open has Krull dimension strictly less than `r`. -/
def fiberOpenComplementDimensionLT {X S : Scheme.{u}} (f : X ⟶ S)
    (U : X.Opens) (r : ℕ) : Prop :=
  ∀ s : S, topologicalKrullDim {x : f.fiber s // x ∉ f.fiberOpen U s} <
    (r : WithBot ℕ∞)

end AlgebraicGeometry.RelativeCycle
