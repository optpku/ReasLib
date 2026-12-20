/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.BaseChange

/-!
# Dimensions of fibres over target points

This module defines the target-indexed Krull dimension of the fibres of a
scheme morphism and records its invariance under base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The function assigning to a point of the target the topological Krull
dimension of the corresponding scheme-theoretic fibre. -/
noncomputable def fiberDimension {X Y : Scheme.{u}} (f : X ⟶ Y) : Y → WithBot ℕ∞ :=
  fun y ↦ topologicalKrullDim (f.fiber y)

end AlgebraicGeometry.Scheme.Hom
