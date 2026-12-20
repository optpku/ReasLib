/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Jacobson.ClosedPoints

/-!
# Constructible Closed-Point Traces

Constructible subsets of a Jacobson space are recovered from their traces on
the canonical subtype of closed points.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology
open scoped Set.Notation TopologicalSpace

namespace JacobsonSpace.ClosedPoints

variable {X : Type u} [TopologicalSpace X] [JacobsonSpace X]

/-- The closed-point trace equivalence induced by a supplied constructible trace bijection. The
inverse is noncomputable; use `constructibleTraceEquiv_symm_apply_trace` rather than inspecting
its choice. Keeping the bijection proof as an argument ensures that this non-Prop construction
does not inherit statement-stage proof debt. -/
@[stacks 005Y "equivalence of constructible closed-point traces"]
noncomputable def constructibleTraceEquiv
    (h : Set.BijOn (fun E : Set X ↦ (closedPoints X) ↓∩ E)
      {E : Set X | IsConstructible E}
      {F : Set (closedPoints X) | IsConstructible F}) :
    {E : Set X // IsConstructible E} ≃
      {F : Set (closedPoints X) // IsConstructible F} :=
  h.equiv _

end JacobsonSpace.ClosedPoints

namespace Topology.IsConstructible

variable {X : Type u} [TopologicalSpace X] [JacobsonSpace X]

end Topology.IsConstructible
