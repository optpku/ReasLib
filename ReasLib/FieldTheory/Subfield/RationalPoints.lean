/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.CrossRefAttribute

/-!
# Rational points of a submodule

@stack 07P3

For a subfield `k ≤ K`, this leaf names the coordinatewise `k`-part of a submodule of a
coordinate power of `K`.  The coordinate type is arbitrary; finite-coordinate descent is
provided by the directed-intersection sibling.  No `Fin`-specific recursion or textbook proof
scaffolding belongs in this owner.
-/

@[expose] public section

universe u v

namespace Subfield

variable {K : Type u} [Field K]

/-- The coordinatewise copy of a subfield in a function space. -/
@[stacks 07P3 "coordinatewise subfield submodule"]
abbrev coordinateSubmodule (k : Subfield K) (ι : Type v) :
    Submodule k (ι → K) :=
  Submodule.pi Set.univ (fun _ : ι ↦ (⊥ : Subalgebra k K).toSubmodule)

namespace CoordinateSubmodule

/- Proof strategy: unfold `coordinateSubmodule`, use `Submodule.mem_pi`, and identify the bottom
subalgebra with the canonical copy of `k` in `K`. -/

/- Proof strategy: rewrite both memberships with `CoordinateSubmodule.mem_iff` and apply `hkl`
to each coordinate. -/

end CoordinateSubmodule

end Subfield

namespace Submodule

variable {K : Type u} [Field K]

/-- The `k`-rational points of a `K`-submodule in a coordinate function space. -/
@[stacks 07P3 "rational points of a coordinate submodule"]
abbrev rationalPoints {ι : Type v} (V : Submodule K (ι → K)) (k : Subfield K) :
    Submodule k (ι → K) :=
  V.restrictScalars k ⊓ k.coordinateSubmodule ι

namespace RationalPoints

/- Proof strategy: unfold `rationalPoints`, use lattice intersection membership, and apply
`Subfield.CoordinateSubmodule.mem_iff`. -/

end RationalPoints

end Submodule
