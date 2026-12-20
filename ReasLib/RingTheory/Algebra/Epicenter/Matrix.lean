/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Algebra.Epicenter
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite matrix criterion for the epicenter

`MatrixExpr g` bundles the complete finite witness.  Its proposition-valued
existence wrapper is equivalent to epicenter membership, so downstream code
may either consume the chosen matrices or use the subalgebra closure API.
-/

@[expose] public section

open Matrix
open scoped TensorProduct

universe u v

namespace Algebra.Epicenter

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A chosen finite matrix expression for `g` whose row and column
contractions lie in the image of the base ring. -/
@[stacks 04VY "finite epicenter matrix expression"]
structure MatrixExpr (g : S) where
  /-- The size of the expression. -/
  size : ℕ
  /-- The row vector over the algebra. -/
  left : Fin size → S
  /-- The column vector over the algebra. -/
  right : Fin size → S
  /-- The coefficient matrix over the base ring. -/
  coeff : Matrix (Fin size) (Fin size) R
  /-- The matrix expression evaluates to `g`. -/
  value : g = dotProduct
    (Matrix.vecMul left (coeff.map (algebraMap R S))) right
  /-- Every row contraction is a scalar from the base ring. -/
  row : ∀ j, Matrix.vecMul left (coeff.map (algebraMap R S)) j ∈
    Set.range (algebraMap R S)
  /-- Every column contraction is a scalar from the base ring. -/
  column : ∀ i, Matrix.mulVec (coeff.map (algebraMap R S)) right i ∈
    Set.range (algebraMap R S)

/-- An element admits some finite epicenter matrix expression. -/
@[stacks 04VY "existence of a finite epicenter matrix expression"]
def HasMatrixExpr (g : S) : Prop :=
  Nonempty (MatrixExpr (R := R) g)

namespace MatrixExpr

end MatrixExpr

namespace HasMatrixExpr

end HasMatrixExpr

end Algebra.Epicenter
