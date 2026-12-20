/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Reduction Method

This file defines `ReductionMethod`, which packages the purely algebraic part of
problem reduction on matrices indexed by general row and column types.
-/

namespace MatDecompFormal.Abstractions

/--
A matrix slicing and reconstruction method with arbitrary row and column index
types `ι`, `κ` for the input and `ιs`, `κs` for the slice, and an arbitrary
entry type `R`.

`IsSliceable` specifies which input matrices are eligible. For an eligible
input, `slice` extracts a subproblem matrix of type `Matrix ιs κs R`, and
`reconstruct` uses the original input and a replacement slice to produce a
matrix of type `Matrix ι κ R`. The law `reconstruct_slice_eq` states that
reconstruction with the original slice recovers the input exactly.
-/
structure ReductionMethod (ι κ ιs κs : Type*) (R : Type*) where
  /-- The eligibility predicate for slicing, which can express a required normal form. -/
  IsSliceable : Matrix ι κ R → Prop

  /-- Extracts the subproblem matrix from an eligible input. -/
  slice : (A : Matrix ι κ R) → (hA : IsSliceable A) → Matrix ιs κs R

  /--
  The reconstruct function assembles a full matrix from the original matrix
  context and a submatrix solution.
  -/
  reconstruct : (A : Matrix ι κ R) → (hA : IsSliceable A) →
                (slice_sol : Matrix ιs κs R) → Matrix ι κ R

  /--
  Correctness of reconstruction: reconstructing with the original slice yields
  the original matrix.
  -/
  reconstruct_slice_eq : ∀ (A : Matrix ι κ R) (hA : IsSliceable A),
                           reconstruct A hA (slice A hA) = A

/--
The identity reduction accepts every matrix, takes the input itself as its slice,
and reconstructs by returning the supplied replacement matrix.
-/
def ReductionMethod.id (ι κ R : Type*) : ReductionMethod ι κ ι κ R where
  IsSliceable := fun _ => True
  slice := fun A _ => A
  reconstruct := fun _ _ replacement => replacement
  reconstruct_slice_eq := fun _ _ => rfl

end MatDecompFormal.Abstractions
