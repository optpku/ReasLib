/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stalk
public import ReasLib.RingTheory.KrullDimension.Relative

/-!
# Local dimensions of fibres of scheme morphisms

The local dimension of a scheme-theoretic fibre at a source point is the local
topological Krull dimension at the corresponding point of that fibre.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The local topological Krull dimension of the fibre of `f` at `x`. -/
noncomputable def fiberDimensionAt {X S : Scheme.{u}}
    (f : X ⟶ S) (x : X) : WithBot ℕ∞ :=
  topologicalKrullDimAt (f.asFiber x)

/-- The locus where the local dimension of the fibre of `f` is at most `n`. -/
noncomputable def fiberDimensionLELocus {X S : Scheme.{u}}
    (f : X ⟶ S) (n : ℕ) : Set X :=
  {x | f.fiberDimensionAt x ≤ (n : WithBot ℕ∞)}

end AlgebraicGeometry.Scheme.Hom
