/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-- The spectahedron is the set of positive semidefinite real `n × n` matrices with
trace `1`. -/
public def spectahedron (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef ∩ {X | Matrix.trace X = 1}

/-- A real `n × n` matrix belongs to the spectahedron exactly when it is positive
semidefinite and has trace `1`. -/
public theorem mem_spectahedron_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ spectahedron n ↔ X.PosSemidef ∧ Matrix.trace X = 1 := by
  rfl
