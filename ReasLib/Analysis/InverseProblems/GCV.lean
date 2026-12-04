/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import ReasLib.Analysis.InverseProblems.InfluenceMatrix
public import ReasLib.Analysis.InverseProblems.SpectralRepresentation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generalized cross-validation

Generalized cross-validation divides the mean squared regularized residual by the
square of the normalized trace of the identity minus the influence matrix. The
parameter criterion minimizes this objective over the supplied family. An
alternative definition uses a supplied estimate of the complementary trace.

With compatible forward and reconstruction spectral representations, the numerator
uses left singular data coordinates weighted by squared filter complements. The
denominator uses the square of the sum of those complements, with the dimension
accounting for normalization.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

universe u w

section TraceEstimate

variable {n : Type u} [Fintype n]
variable {τ : Type w}

/-- The trace-estimated generalized cross-validation objective uses the
predictive risk of the residual and the supplied estimate of the trace of
the identity minus the influence matrix at each parameter. -/
def gcvWithTraceEstimate (residual : τ → EuclideanSpace ℝ n)
    (traceEstimate : τ → ℝ) : τ → ℝ :=
  fun a ↦ predictiveRisk (residual a) /
    ((traceEstimate a / (Fintype.card n : ℝ)) ^ 2)

/-- At parameter `a`, trace-estimated generalized cross-validation divides
the predictive risk by the square of the trace estimate normalized by the
number of observations. -/
@[simp] theorem gcvWithTraceEstimate_apply (residual : τ → EuclideanSpace ℝ n)
    (traceEstimate : τ → ℝ) (a : τ) :
    gcvWithTraceEstimate residual traceEstimate a =
      predictiveRisk (residual a) /
        ((traceEstimate a / (Fintype.card n : ℝ)) ^ 2) := rfl

end TraceEstimate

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

/-- If orthogonal `U` diagonalizes `Aα` with weights `wα (s i ^ 2)`,
the complementary trace is the dimension minus the sum of the weights.
The generalized cross-validation value at `d` divides the predictive risk of
the regularized residual by the square of this difference divided by the dimension. -/
theorem gcvValue_eq_of_spectralRep
    (Aα U : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (d : EuclideanSpace ℝ n) (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hAα : Aα = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * U.transpose) :
    gcvValue Aα d =
      predictiveRisk (regularizedResidual Aα d) /
        ((((Fintype.card n : ℝ) - ∑ i, wα (s i ^ 2)) / (Fintype.card n : ℝ)) ^ 2) := by
  rw [gcvValue_def, Matrix.trace_one_sub_eq_card_sub_sum_of_spectralRep Aα U wα s hU hAα]

/-- For a forward matrix and reconstruction matrix with matching spectral
representations, generalized cross-validation divides the residual risk by the
square of the dimension minus the sum of the spectral filter weights, normalized
by the dimension before squaring. -/
theorem gcvValue_influenceMatrix_eq_of_filterRep
    (K U V Rα : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (d : EuclideanSpace ℝ n)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    gcvValue (influenceMatrix K Rα) d =
      predictiveRisk (regularizedResidual (influenceMatrix K Rα) d) /
        ((((Fintype.card n : ℝ) - ∑ i : n, wα (s i ^ 2)) / (Fintype.card n : ℝ)) ^ 2) :=
  gcvValue_eq_of_spectralRep (influenceMatrix K Rα) U wα s d hRα.orthogonalU
    (influenceMatrix_eq_spectralRep K U V Rα wα s hK hRα)

/-- The dimension minus the sum of the spectral filter weights equals the sum
of the pointwise complements of those weights. -/
lemma card_sub_sum_filterWeights_eq_sum_complements
    (wα : ℝ → ℝ) (s : n → ℝ) :
    (Fintype.card n : ℝ) - ∑ i : n, wα (s i ^ 2) =
      ∑ i : n, (1 - wα (s i ^ 2)) := by
  calc
    (Fintype.card n : ℝ) - ∑ i : n, wα (s i ^ 2)
        = (∑ i : n, (1 : ℝ)) - ∑ i : n, wα (s i ^ 2) := by simp
    _ = ∑ i : n, (1 - wα (s i ^ 2)) := by rw [Finset.sum_sub_distrib]

/-- For matching forward and reconstruction spectral representations, generalized
cross-validation is the dimension times the sum of squared data coordinates
weighted by squared filter complements, divided by the square of the sum of the
filter complements. The data coordinates are taken in the left orthogonal basis. -/
theorem gcvValue_influenceMatrix_eq_spectralSum
    (K U V Rα : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (d ξ : EuclideanSpace ℝ n)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s)
    (hξ : Uᵀ.toEuclideanLin d = ξ) :
    gcvValue (influenceMatrix K Rα) d =
      ((Fintype.card n : ℝ) *
          ∑ i : n, (1 - wα (s i ^ 2)) ^ 2 * (ξ i) ^ 2) /
        (∑ i : n, (1 - wα (s i ^ 2))) ^ 2 := by
  rw [gcvValue_influenceMatrix_eq_of_filterRep K U V Rα wα s d hK hRα,
    predictiveRisk_regularizedResidual_eq_spectralSum K U V Rα wα s d ξ hK hRα hξ,
    card_sub_sum_filterWeights_eq_sum_complements wα s]
  set cardR : ℝ := (Fintype.card n : ℝ)
  set numerator : ℝ := ∑ i : n, (1 - wα (s i ^ 2)) ^ 2 * (ξ i) ^ 2
  set denominator : ℝ := ∑ i : n, (1 - wα (s i ^ 2))
  change (numerator / cardR) / ((denominator / cardR) ^ 2) =
    (cardR * numerator) / denominator ^ 2
  by_cases hcard : cardR = 0
  · simp [hcard]
  · by_cases hden : denominator = 0
    · simp [hden]
    · field_simp [hcard, hden] <;> ring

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
