/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import ReasLib.Analysis.InverseProblems.InfluenceMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr

/-!
# Generalized cross-validation for influence matrices

The generalized cross-validation value divides the predictive risk of the regularized
residual by the square of the normalized complementary trace. Evaluating this value along
a family of influence matrices defines an objective whose global minimizers are
generalized cross-validation parameters.
-/

@[expose] public section

noncomputable section

universe u w

section GCVValue

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The generalized cross-validation value for an influence matrix is the predictive risk
of the regularized residual divided by the squared normalized trace of the identity minus
the influence matrix. -/
def gcvValue (A : Matrix n n ℝ) (d : EuclideanSpace ℝ n) : ℝ :=
  predictiveRisk (regularizedResidual A d) /
    ((Matrix.trace (1 - A) / (Fintype.card n : ℝ)) ^ 2)

/-- The generalized cross-validation value is the residual risk divided by the square
of the trace of `1 - A` normalized by the number of indices. -/
@[simp] theorem gcvValue_def (A : Matrix n n ℝ) (d : EuclideanSpace ℝ n) :
    gcvValue A d =
      predictiveRisk (regularizedResidual A d) /
        ((Matrix.trace (1 - A) / (Fintype.card n : ℝ)) ^ 2) := by
  simp [gcvValue]

end GCVValue

section GCV

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {τ : Type w}

/-- The generalized cross-validation objective evaluates the generalized cross-validation
value at each influence matrix in a parameterized family. -/
def gcv (Afamily : τ → Matrix n n ℝ) (d : EuclideanSpace ℝ n) : τ → ℝ :=
  fun a ↦ gcvValue (Afamily a) d

/-- At parameter `a`, the generalized cross-validation objective equals the value for
the influence matrix `Afamily a`. -/
@[simp] theorem gcv_eq_gcvValue (Afamily : τ → Matrix n n ℝ) (d : EuclideanSpace ℝ n)
    (a : τ) :
    gcv Afamily d a = gcvValue (Afamily a) d := by
  simp [gcv]

/-- A generalized cross-validation parameter minimizes the objective over all parameters. -/
def IsGCVParameter (Afamily : τ → Matrix n n ℝ) (d : EuclideanSpace ℝ n)
    (a : τ) : Prop :=
  IsMinOn (gcv Afamily d) Set.univ a

/-- A parameter is a generalized cross-validation parameter exactly when it minimizes
the family's objective on `Set.univ`. -/
@[simp] theorem IsGCVParameter_iff (Afamily : τ → Matrix n n ℝ) (d : EuclideanSpace ℝ n)
    (a : τ) :
    IsGCVParameter Afamily d a ↔ IsMinOn (gcv Afamily d) Set.univ a := Iff.rfl

end GCV

end
