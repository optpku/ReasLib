/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope

/-!
# Chow groups and envelopes

This file defines the descent complex associated to a proper morphism and states its
exactness for envelopes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Descent

variable {S X Y : Scheme.{u}}

/-- The self-pullback of `f`, regarded over `S` through its first projection. -/
abbrev relation (p : X ⟶ S) (f : Y ⟶ X) : Over S :=
  Over.mk (pullback.fst f f ≫ f ≫ p)

end AlgebraicGeometry.ChowGroup.Descent

namespace AlgebraicGeometry.ChowGroup.Envelope

end AlgebraicGeometry.ChowGroup.Envelope
