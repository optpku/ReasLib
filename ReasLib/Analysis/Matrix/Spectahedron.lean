/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The spectahedron

The spectahedron consists of positive semidefinite real square matrices with trace one.
Its membership lemma exposes the semidefinite constraint and the trace normalization
as separate conditions.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

/-- The spectahedron is the set of positive semidefinite real `n × n` matrices with
trace `1`. -/
public def spectahedron (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef ∩ {X | Matrix.trace X = 1}

/-- A real `n × n` matrix belongs to the spectahedron exactly when it is positive
semidefinite and has trace `1`. -/
public theorem mem_spectahedron_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ spectahedron n ↔ X.PosSemidef ∧ Matrix.trace X = 1 := by
  rfl
