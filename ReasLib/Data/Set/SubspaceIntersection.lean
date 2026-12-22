/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.Data.Set.Operations

/-!
# Restriction of a set to a subspace

The preimage under the subtype inclusion describes the selected objects of
a groupoid, the core of a deformation retract and the carrier of a chain.
-/

@[expose] public section

namespace Set

/-- The intersection of `A` and `B`, regarded as a subset of `B`. -/
def subspaceIntersection {X : Type*} (A B : Set X) : Set B :=
  Subtype.val ⁻¹' A

end Set
