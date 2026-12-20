/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Matrix decomposition schemas

A matrix decomposition schema specifies the factor data, admissibility conditions, and
reconstruction relation for a factorization. A matrix admits a decomposition when one
factor witness satisfies both conditions.
-/

namespace MatDecompFormal.Abstractions

/--
A factorization specification for matrices with arbitrary row index type `ι`,
column index type `κ`, and entry type `R`. The schema bundles the factor type
with a predicate for admissible factors and a relation expressing how the factors
reconstruct the original matrix.
-/
structure DecompositionSchema (ι κ : Type*) (R : Type*) where
  /--
  The type of the decomposed factors, for example
  `Matrix ι ι R × Matrix ι κ R` for a rectangular QR decomposition.
  -/
  Factors : Type*
  /-- The admissibility condition on the factors. -/
  property : Factors → Prop
  /-- The reconstruction relation between the original matrix and the factors. -/
  equation : Matrix ι κ R → Factors → Prop

/--
`HasDecomposition sch A` asserts that there are factors of type `sch.Factors`
that satisfy the admissibility condition and reconstruct `A` according to `sch`.
-/
def HasDecomposition {ι κ R}
    (sch : DecompositionSchema ι κ R) (A : Matrix ι κ R) : Prop :=
  ∃ (factors : sch.Factors), sch.property factors ∧ sch.equation A factors

/-- A matrix admits a decomposition exactly when the same factor witness satisfies
the schema's admissibility condition and reconstruction relation. -/
theorem hasDecomposition_iff {ι κ R}
    (sch : DecompositionSchema ι κ R) (A : Matrix ι κ R) :
    HasDecomposition sch A ↔ ∃ factors : sch.Factors, sch.property factors ∧ sch.equation A factors :=
  Iff.rfl

end MatDecompFormal.Abstractions
