/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import ReasLib.Analysis.Matrix.GramOperator

/-!
# Spectral radius of a linear matrix family

`Matrix.spectralRadiusObjective` maps a Euclidean coefficient vector to the
real spectral radius of the associated linear combination of a fixed family
of real symmetric matrices. The evaluation lemma writes the matrix as the
sum of the coefficient matrices weighted by the coordinates of the vector.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Matrix

variable {p n : ℕ}

/-- A family of real symmetric matrices defines an objective on Euclidean coefficient vectors
by taking the spectral radius of the linear matrix combination and converting it to `ℝ`. -/
def spectralRadiusObjective
    (coeffMatrices : Fin p → ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) :
    EuclideanSpace ℝ (Fin p) → ℝ :=
  fun x ↦
    (spectralRadius ℝ
      ((Matrix.linearCombination fun i ↦ (coeffMatrices i : Matrix (Fin n) (Fin n) ℝ)) x)).toReal

/-- The objective at `x` is the real value of the spectral radius of the sum of the
symmetric coefficient matrices weighted by the coordinates of `x`. -/
theorem spectralRadiusObjective_apply
    (coeffMatrices : Fin p → ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)))
    (x : EuclideanSpace ℝ (Fin p)) :
    spectralRadiusObjective coeffMatrices x =
      (spectralRadius ℝ
        (∑ i : Fin p, x i • (coeffMatrices i : Matrix (Fin n) (Fin n) ℝ))).toReal := by
  simpa [spectralRadiusObjective] using
    congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (spectralRadius ℝ A).toReal)
      (Matrix.linearCombination_apply (fun i ↦ (coeffMatrices i : Matrix (Fin n) (Fin n) ℝ)) x)

end Matrix
