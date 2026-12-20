/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Homotopy.Path

/-!
# The path-class model for the universal cover

For a pointed topological space `(B, b)`, `universalCoverCandidate b` is the dependent
sum over `x : B` of paths from `b` to `x` modulo homotopy relative to the endpoints.
The first projection sends the class of a path to its endpoint at time `1`.
-/

@[expose] public section

universe u

open Path.Homotopic.Quotient

/-- The universal-cover candidate over a basepoint is the total space of
endpoint-fixed homotopy classes of paths, indexed by their endpoints. -/
abbrev universalCoverCandidate {B : Type u} [TopologicalSpace B] (b : B) : Type u :=
  Σ x : B, Path.Homotopic.Quotient b x

/-- The endpoint projection of a path-represented point is the path endpoint. -/
@[simp] theorem universalCoverCandidate_mk_fst_eq_endpoint
    {B : Type u} [TopologicalSpace B] (b : B) {x : B} (f : Path b x) :
    (⟨x, mk f⟩ : universalCoverCandidate b).1 = f 1 := by
  simp
