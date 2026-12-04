/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Matrix.QuadraticAffine

/-!
The quadratic-affine definitions and identities are re-exported from the canonical analysis
module. Keeping that implementation preserves the target API and gives the source linear
algebra import path the same definitions without duplicating declarations.
-/
