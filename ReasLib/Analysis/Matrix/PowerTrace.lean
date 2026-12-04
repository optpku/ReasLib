/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import ReasLib.Analysis.Matrix.SymmetricFrobenius
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Mul
import ReasLib.Analysis.Matrix.TraceExp
import ReasLib.Analysis.Matrix.PosSemidefPowerTrace
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import ReasLib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Derivatives of matrix power traces

On the real symmetric Frobenius space, `X ↦ trace (X^k)` is smooth.
For positive degree its first derivative pairs `k X^(k-1)` with the
direction in the Frobenius inner product. Its Hessian on two copies
of a direction `H` is a sum of mixed traces with two insertions of `H`.
An upper bound pairs the ordered `(k - 2)`nd powers of the absolute
eigenvalues of `X` with the squared absolute eigenvalues of `H` and
multiplies the pairing by `k(k - 1)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
-/

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius RightActions

noncomputable section

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- For square real matrices, the trace of the sum of insertions of `H` into the
power of `A` is `k * trace (H * A^(k - 1))`, including the empty sum at zero. -/
private theorem tracePowInsertions_eq_natCast_mul_trace_mul_powPred
    (A H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.trace ((Finset.range k).sum fun i ↦ A ^ (k - 1 - i) * H * A ^ i) =
      (k : ℝ) * Matrix.trace (H * A ^ (k - 1)) := by
  cases k with
  | zero => simp
  | succ m => simpa [Nat.cast_succ] using! Matrix.trace_sum_insertions A H m

/-- The inclusion of real symmetric matrices into the ambient Frobenius space as a
continuous linear map. -/
private def symmetricInclusion : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let bundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ⟨f, f.continuous_of_finiteDimensional⟩
  bundle (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).subtype

/-- The continuous inclusion sends a symmetric matrix to its underlying matrix. -/
@[simp] private theorem symmetricInclusion_apply (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    symmetricInclusion (n := n) X = (X : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- Restricting an ambient Fréchet derivative to symmetric matrices composes its
linear map with the continuous inclusion. -/
private theorem ambientHasFDerivAt_comp_symmetricInclusion
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} {f' : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ} {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hf : HasFDerivAt f f' (symmetricInclusion (n := n) X)) :
    HasFDerivAt
      (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ f (symmetricInclusion (n := n) Y))
      (f' ∘L symmetricInclusion (n := n))
      X := by
  simpa [Function.comp_def] using! hf.comp X (symmetricInclusion (n := n)).hasFDerivAt

/-- The ambient trace-power derivative map at a symmetric base point `X` is the
trace after right multiplication by `X^(k - 1)`, scaled by `k`. -/
private def ambientPowerTraceDerivative
    (k : ℕ) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (k : ℝ) •
    (Matrix.traceCLM (ι := Fin n)).comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip ((X : Matrix (Fin n) (Fin n) ℝ) ^ (k - 1)))

/-- The ambient trace-power derivative map sends `H` to
`k * trace (H * X^(k - 1))`. -/
@[simp] private theorem ambientPowerTraceDerivative_apply
    (k : ℕ) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (H : Matrix (Fin n) (Fin n) ℝ) :
    ambientPowerTraceDerivative (n := n) k X H =
      (k : ℝ) * Matrix.trace (H * ((X : Matrix (Fin n) (Fin n) ℝ) ^ (k - 1))) := by
  rfl

/-- The continuous linear derivative map for the trace power on symmetric matrices
is the restriction of the ambient trace-power derivative map. -/
private def powerTraceDerivative
    (k : ℕ) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ :=
  (ambientPowerTraceDerivative (n := n) k X).comp (symmetricInclusion (n := n))

/-- The restricted trace-power derivative map sends a symmetric direction `H` to
`k * trace (H * X^(k - 1))` in the ambient matrices. -/
@[simp] private theorem powerTraceDerivative_apply
    (k : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    powerTraceDerivative (n := n) k X H =
      (k : ℝ) * Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * ((X : Matrix (Fin n) (Fin n) ℝ) ^ (k - 1))) := by
  -- Reduce the restricted derivative to the ambient alias on the matrix representative of `H`.
  simp [powerTraceDerivative, ambientPowerTraceDerivative_apply]

/-- The trace-power map on real symmetric matrices has the restricted ambient
Fréchet derivative for every natural exponent. -/
private theorem powerTrace_hasFDerivAt
    (k : ℕ) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    HasFDerivAt
      (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ)
      (powerTraceDerivative (n := n) k X)
      X := by
  -- Differentiate the ambient trace power and then restrict along the inclusion.
  have hpow := hasFDerivAt_pow' (𝕜 := ℝ) (k) (x := (X : Matrix (Fin n) (Fin n) ℝ))
  have htrace :
      HasFDerivAt
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace (A ^ k))
        (((Matrix.traceCLM (ι := Fin n)).comp
            (∑ i ∈ Finset.range k,
              (X : Matrix (Fin n) (Fin n) ℝ) ^ (k.pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <• (X : Matrix (Fin n) (Fin n) ℝ) ^ i)) :
          Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ)
        (X : Matrix (Fin n) (Fin n) ℝ) := by
    -- Postcompose the power derivative with the continuous trace functional.
    have htraceCLM :
        HasFDerivAt
          ((Matrix.traceCLM (ι := Fin n)) ∘ fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ k)
          (((Matrix.traceCLM (ι := Fin n)).comp
              (∑ i ∈ Finset.range k,
                (X : Matrix (Fin n) (Fin n) ℝ) ^ (k.pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
                  (X : Matrix (Fin n) (Fin n) ℝ) ^ i)) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ)
          (X : Matrix (Fin n) (Fin n) ℝ) := by
      simpa using! (Matrix.traceCLM (ι := Fin n)).hasFDerivAt.comp (X : Matrix (Fin n) (Fin n) ℝ) hpow
    simpa [Function.comp_def, Matrix.traceCLM_apply] using! htraceCLM
  have hcollapsed :
      HasFDerivAt
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace (A ^ k))
        (ambientPowerTraceDerivative (n := n) k X)
        (X : Matrix (Fin n) (Fin n) ℝ) := by
    -- Collapse the insertion sum under the trace to the scalar textbook derivative.
    refine htrace.congr_fderiv ?_
    ext H
    simpa [ambientPowerTraceDerivative_apply, Nat.pred_eq_sub_one] using!
      tracePowInsertions_eq_natCast_mul_trace_mul_powPred (A := (X : Matrix (Fin n) (Fin n) ℝ)) (H := H) k
  have hrestricted :
      HasFDerivAt
        (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ Matrix.trace ((symmetricInclusion (n := n) Y) ^ k))
        (powerTraceDerivative (n := n) k X)
        X := by
    simpa [Function.comp_def, powerTraceDerivative] using!
      ambientHasFDerivAt_comp_symmetricInclusion (n := n) hcollapsed
  simpa [powerTrace, powerTraceDerivative, symmetricInclusion_apply]
    using! hrestricted

/-- The derivative of the scalar function `Y ↦ k * ⟪Y^(k - 1), H⟫_F` at `X` along
`H` is the sum of the transposed power insertions paired with `H` by trace. -/
private theorem powerTraceDirectionalFDeriv_eq_frobenius_sum
    (k : ℕ) (hk : 1 ≤ k) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    fderiv ℝ (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ (k : ℝ) * ⟪Y ^ (k - 1), H⟫_F) X H =
      (k : ℝ) *
        (Finset.range (k - 1)).sum fun p ↦
          Matrix.trace
            (((((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
                ((X ^ (k - 2 - p) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))ᵀ) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
  have hpow := hasFDerivAt_pow' (𝕜 := ℝ) (k - 1) (x := (X : Matrix (Fin n) (Fin n) ℝ))
  have hmul :
      HasFDerivAt
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ (k - 1) * (H : Matrix (Fin n) (Fin n) ℝ))
        ((((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)).comp
            (∑ i ∈ Finset.range (k - 1),
              (X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
                (X : Matrix (Fin n) (Fin n) ℝ) ^ i)) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
        (X : Matrix (Fin n) (Fin n) ℝ) := by
    -- Postcompose with right multiplication by the fixed direction `H`.
    have hmulCLM :
        HasFDerivAt
          (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)) ∘ fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ (k - 1))
          ((((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)).comp
              (∑ i ∈ Finset.range (k - 1),
                (X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
                  (X : Matrix (Fin n) (Fin n) ℝ) ^ i)) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
          (X : Matrix (Fin n) (Fin n) ℝ) := by
      simpa using! ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt.comp (X : Matrix (Fin n) (Fin n) ℝ) hpow
    simpa [Function.comp_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using! hmulCLM
  have htrace :
      HasFDerivAt
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (k : ℝ) * Matrix.trace (A ^ (k - 1) * (H : Matrix (Fin n) (Fin n) ℝ)))
        ((k : ℝ) •
          ((Matrix.traceCLM (ι := Fin n)).comp
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)).comp
              (∑ i ∈ Finset.range (k - 1),
                (X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
                  (X : Matrix (Fin n) (Fin n) ℝ) ^ i))) )
        (X : Matrix (Fin n) (Fin n) ℝ) := by
    -- Apply trace to the differentiated right-multiplied power and then scale by `k`.
    have htraceBase :
        HasFDerivAt
          (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace (A ^ (k - 1) * (H : Matrix (Fin n) (Fin n) ℝ)))
          (((Matrix.traceCLM (ι := Fin n)).comp
              (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)).comp
                (∑ i ∈ Finset.range (k - 1),
                  (X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
                    (X : Matrix (Fin n) (Fin n) ℝ) ^ i))) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ)
          (X : Matrix (Fin n) (Fin n) ℝ) := by
      have htraceCLM :
          HasFDerivAt
            ((Matrix.traceCLM (ι := Fin n)) ∘ fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ (k - 1) * (H : Matrix (Fin n) (Fin n) ℝ))
            (((Matrix.traceCLM (ι := Fin n)).comp
                (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)).comp
                  (∑ i ∈ Finset.range (k - 1),
                    (X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
                      (X : Matrix (Fin n) (Fin n) ℝ) ^ i))) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ)
            (X : Matrix (Fin n) (Fin n) ℝ) := by
        simpa using! (Matrix.traceCLM (ι := Fin n)).hasFDerivAt.comp (X : Matrix (Fin n) (Fin n) ℝ) hmul
      simpa [Function.comp_def, Matrix.traceCLM_apply] using! htraceCLM
    simpa [smul_eq_mul] using! htraceBase.const_smul (k : ℝ)
  have hrestricted :
      HasFDerivAt
        (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
          (k : ℝ) * Matrix.trace (((symmetricInclusion (n := n) Y) ^ (k - 1)) * (H : Matrix (Fin n) (Fin n) ℝ)))
        ((((k : ℝ) •
            ((Matrix.traceCLM (ι := Fin n)).comp
              (((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (H : Matrix (Fin n) (Fin n) ℝ)).comp
                (∑ i ∈ Finset.range (k - 1),
                  (X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - i) •> ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
                    (X : Matrix (Fin n) (Fin n) ℝ) ^ i)))) ) ∘L symmetricInclusion (n := n))
        X := by
    simpa [Function.comp_def] using!
      ambientHasFDerivAt_comp_symmetricInclusion (n := n) htrace
  have happlyTrace :
      fderiv ℝ
          (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
            (k : ℝ) * Matrix.trace (((symmetricInclusion (n := n) Y) ^ (k - 1)) * (H : Matrix (Fin n) (Fin n) ℝ)))
          X H =
        (k : ℝ) *
          (Finset.range (k - 1)).sum fun p ↦
            Matrix.trace ((((X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - p) * (H : Matrix (Fin n) (Fin n) ℝ) *
              (X : Matrix (Fin n) (Fin n) ℝ) ^ p)) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
    -- Evaluate the restricted derivative at `H` and distribute the trace over the sum.
    have derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt f L x) :
        fderiv ℝ f x = L := h.fderiv
    rw [derivative hrestricted]
    change (k : ℝ) * Matrix.trace
      ((∑ i ∈ Finset.range (k - 1),
        (X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - i) •>
          ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ) <•
          (X : Matrix (Fin n) (Fin n) ℝ) ^ i) (H : Matrix (Fin n) (Fin n) ℝ) *
        (H : Matrix (Fin n) (Fin n) ℝ)) = _
    congr 1
    rw [_root_.sum_apply, Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have htarget :
      (Finset.range (k - 1)).sum
          (fun p ↦
            Matrix.trace
              ((((X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - p) * (H : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) ^ p)) * (H : Matrix (Fin n) (Fin n) ℝ))) =
        (Finset.range (k - 1)).sum fun p ↦
          Matrix.trace
            (((((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
                ((X ^ (k - 2 - p) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))ᵀ) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
    -- Use symmetry to rewrite the summands into the theorem's transpose spelling.
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hp_le : p ≤ k - 2 := by
      have hp_lt : p < k - 1 := Finset.mem_range.mp hp
      omega
    have hpowIndex : (k - 1).pred - p = k - 2 - p := by
      calc
        (k - 1).pred - p = ((k - 1) - 1) - p := by rw [Nat.pred_eq_sub_one]
        _ = k - 2 - p := by omega
    calc
      Matrix.trace ((((X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - p) * (H : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) ^ p)) * (H : Matrix (Fin n) (Fin n) ℝ))
          = Matrix.trace ((((X : Matrix (Fin n) (Fin n) ℝ) ^ (k - 2 - p) * (H : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) ^ p)) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
              rw [hpowIndex]
      _ = Matrix.trace
            (((((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
                ((X ^ (k - 2 - p) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))ᵀ) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
            simp [RealSymmetricMatrixSpace.coe_pow, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc,
              (mem_iff_isSymm.mp X.property).eq, (mem_iff_isSymm.mp H.property).eq]
  -- Express the scalar function as an ambient trace before applying the derivative formula.
  have htraceSurface :
      (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ (k : ℝ) * ⟪Y ^ (k - 1), H⟫_F) =
        (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
          (k : ℝ) * Matrix.trace (((symmetricInclusion (n := n) Y) ^ (k - 1)) * (H : Matrix (Fin n) (Fin n) ℝ))) := by
    funext Y
    rw [frobeniusInner_eq_trace_mul, coe_pow]
    rw [Matrix.trace_mul_comm]
    simp [symmetricInclusion_apply]
  calc
    fderiv ℝ (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ (k : ℝ) * ⟪Y ^ (k - 1), H⟫_F) X H
        = fderiv ℝ
            (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
              (k : ℝ) * Matrix.trace (((symmetricInclusion (n := n) Y) ^ (k - 1)) * (H : Matrix (Fin n) (Fin n) ℝ)))
            X H := by rw [htraceSurface]
    _ = (k : ℝ) *
          (Finset.range (k - 1)).sum fun p ↦
            Matrix.trace
              ((((X : Matrix (Fin n) (Fin n) ℝ) ^ ((k - 1).pred - p) * (H : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) ^ p)) *
                (H : Matrix (Fin n) (Fin n) ℝ)) := happlyTrace
    _ = (k : ℝ) *
          (Finset.range (k - 1)).sum fun p ↦
            Matrix.trace
              (((((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
                  ((X ^ (k - 2 - p) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))ᵀ) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
              rw [htarget]

/-- For `k ≥ 1`, the trace-power map `X ↦ trace (X^k)` on real symmetric matrices
is twice continuously Fréchet differentiable. -/
public theorem powerTrace_contDiff
    (k : ℕ) (hk : 1 ≤ k) :
    ContDiff ℝ 2 (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) := by
  have _ : 0 < k := Nat.succ_le_iff.mp hk
  -- The ambient polynomial owner `A ↦ trace (A^k)` is `C²`, and restricting along the bundled
  -- inclusion `𝕊^n ↪ Matrix (Fin n) (Fin n) ℝ` preserves that regularity.
  have hambientPow : ContDiff ℝ 2 (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A ^ k) := by
    fun_prop
  have hambientTrace : ContDiff ℝ 2 (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace (A ^ k)) := by
    simpa [Function.comp_def, Matrix.traceCLM_apply] using!
      (Matrix.traceCLM (ι := Fin n)).contDiff.comp hambientPow
  have hrestricted :
      ContDiff ℝ 2 (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ Matrix.trace ((symmetricInclusion (n := n) Y) ^ k)) := by
    simpa [Function.comp_def] using! hambientTrace.comp (symmetricInclusion (n := n)).contDiff
  -- The ambient trace polynomial is smooth for every exponent.
  simpa [powerTrace, symmetricInclusion_apply] using! hrestricted

/-- For `k ≥ 1`, the Fréchet derivative of `X ↦ trace (X^k)` on real symmetric
matrices in direction `H` is `k * ⟪X^(k - 1), H⟫_F`. -/
public theorem powerTrace_fderiv_eq_frobenius
    (k : ℕ) (hk : 1 ≤ k) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    fderiv ℝ (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X H =
      (k : ℝ) * ⟪X ^ (k - 1), H⟫_F := by
  have _ : 0 < k := Nat.succ_le_iff.mp hk
  have hderiv : fderiv ℝ
      (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X H =
        powerTraceDerivative (n := n) k X H := by
    have derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt f L x) :
        fderiv ℝ f x = L := h.fderiv
    exact congrArg (fun L ↦ L H) (derivative (powerTrace_hasFDerivAt k X))
  calc
    fderiv ℝ (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X H
        = powerTraceDerivative (n := n) k X H := hderiv
    _ = (k : ℝ) * Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * ((X : Matrix (Fin n) (Fin n) ℝ) ^ (k - 1))) := by
          simp [powerTraceDerivative_apply]
    _ = (k : ℝ) * ⟪X ^ (k - 1), H⟫_F := by
          rw [frobeniusInner_eq_trace_mul, coe_pow]

/-- For `k ≥ 1`, the second Fréchet derivative of `X ↦ trace (X^k)` on two copies
of a symmetric direction `H` is the Frobenius trace sum
`k ∑_{p=0}^{k-2} trace ((X^p H X^(k-2-p))ᵀ H)`. -/
public theorem powerTrace_iteratedFDeriv_two_eq_frobenius_sum
    (k : ℕ) (hk : 1 ≤ k) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    iteratedFDeriv ℝ 2 (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X ![H, H] =
      (k : ℝ) *
        (Finset.range (k - 1)).sum fun p ↦
          Matrix.trace
            (((((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
                ((X ^ (k - 2 - p) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))ᵀ) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
  -- Differentiate the derivative field after evaluation on the fixed direction.
  have iterated_eq_directional {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x h : E) :
      iteratedFDeriv ℝ 2 f x ![h, h] =
        fderiv ℝ (fun y ↦ fderiv ℝ f y h) x h := by
    have hdiff := (hf.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt
      (x := x) one_ne_zero
    have happly := fderiv_clm_apply (x := x) (u := fun _ ↦ h)
      hdiff (differentiableAt_const h)
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at happly
    simp [iteratedFDeriv_two_apply, happly]
  have hiter := iterated_eq_directional (powerTrace_contDiff k hk) X H
  have hreplace :
      (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ fderiv ℝ (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) Y H) =
        (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ (k : ℝ) * ⟪Y ^ (k - 1), H⟫_F) := by
    -- Replace the scalar directional derivative by the closed first-derivative formula.
    funext Y
    exact powerTrace_fderiv_eq_frobenius (n := n) k hk Y H
  calc
    iteratedFDeriv ℝ 2 (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X ![H, H]
        = fderiv ℝ (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ fderiv ℝ (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) Y H) X H := hiter
    _ = fderiv ℝ (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ (k : ℝ) * ⟪Y ^ (k - 1), H⟫_F) X H := by
          rw [hreplace]
    _ = (k : ℝ) *
          (Finset.range (k - 1)).sum fun p ↦
            Matrix.trace
              (((((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
                  ((X ^ (k - 2 - p) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))ᵀ) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
            exact powerTraceDirectionalFDeriv_eq_frobenius_sum (n := n) k hk X H

open scoped MatrixOrder NNReal RealSymmetricMatrixSpace

/-- The mixed trace summand at index `p` in the quadratic form of the trace-power Hessian. -/
private abbrev mixed_trace_term
    (k p : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  ((((X : Matrix (Fin n) (Fin n) ℝ)).transpose ^ (k - 2 - p)) *
      (((H : Matrix (Fin n) (Fin n) ℝ)).transpose * ((((X : Matrix (Fin n) (Fin n) ℝ)).transpose ^ p) * (H : Matrix (Fin n) (Fin n) ℝ)))).trace

/-- The ordered spectral pairing of the natural powers of the eigenvalues of `CFC.abs X`
with the squared eigenvalues of `CFC.abs H`. -/
private abbrev abs_eigenvalue_pairing
    (k : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  ∑ i : Fin n,
    (((Matrix.nonneg_iff_posSemidef.mp
        (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (k - 2)) *
      (((Matrix.nonneg_iff_posSemidef.mp
          (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (2 : ℕ))

/-- The matrix absolute value of a real symmetric matrix as an element of the positive semidefinite cone. -/
private abbrev abs_psd
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : 𝕊^n₊ :=
  ⟨RealSymmetricMatrixSpace.abs X, Matrix.nonneg_iff_posSemidef.mp (RealSymmetricMatrixSpace.abs_nonneg X)⟩

/-- The nonnegative real power of the matrix absolute value, viewed in the symmetric submodule. -/
private abbrev abs_psd_pow
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (p : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  (((abs_psd X) ^ p : 𝕊^n₊) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The trace pairing of the transposed sandwich `X^p H X^(k - 2 - p)` with `H`. -/
private abbrev sandwich_trace_term
    (k p : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  Matrix.trace
    (((((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
        ((X ^ (k - 2 - p) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).transpose) * (H : Matrix (Fin n) (Fin n) ℝ))


/-- The ordered eigenvalue pairing of the cone power of the matrix absolute value of `X`
with the symmetric square of `H`. -/
private abbrev abs_psd_power_pairing
    (k : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  ∑ i : Fin n,
    ((mem_iff_isSymm.mp (abs_psd_pow X (((k - 2 : ℕ) : ℝ≥0))).property).isHermitian_of_real).eigenvalues i *
      ((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).eigenvalues i

/-- The exponent-one cone power of the matrix absolute value has the ordered eigenvalues of
the ambient matrix absolute value. -/
private theorem abs_psd_eigenvalues_eq_ambient_abs_eigenvalues
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ((mem_iff_isSymm.mp (abs_psd_pow X 1).property).isHermitian_of_real).eigenvalues =
      (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues := by
  -- Both Hermitian structures live on the same ambient matrix `CFC.abs X`, so proof irrelevance
  -- reduces the eigenvalue identification to equality of the underlying matrices.
  have habsHerm : (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian
  have hcoe_pow :
      (((abs_psd_pow X (1 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) =
        (((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (1 : ℝ≥0)) : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [abs_psd_pow, abs_psd, RealSymmetricMatrixSpace.coe_abs] using
      (PositiveSemidefiniteCone.coe_pow (abs_psd X) (1 : ℝ≥0))
  have hcoe : (((abs_psd_pow X (1 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = CFC.abs (X : Matrix (Fin n) (Fin n) ℝ) := by
    calc
      (((abs_psd_pow X (1 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))
          = (((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (1 : ℝ≥0)) : Matrix (Fin n) (Fin n) ℝ) := hcoe_pow
      _ = CFC.abs (X : Matrix (Fin n) (Fin n) ℝ) := by
            simpa using (CFC.nnrpow_one (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)))
  exact
    ((habsHerm.eigenvalues_eq_eigenvalues_iff ((mem_iff_isSymm.mp (abs_psd_pow X 1).property).isHermitian_of_real)).2 <| by
      simp [hcoe]).symm

/-- The matrix underlying the cone power of the absolute value is the ambient nonnegative power. -/
private theorem abs_psd_pow_coe_eq_ambient_abs_nnrpow
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (p : ℝ≥0) :
    (((abs_psd_pow X p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = (((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ p) : Matrix (Fin n) (Fin n) ℝ) := by
  -- Unfold the cone packaging once so later spectral rewrites can stay on the ambient matrix side.
  simpa [abs_psd_pow, abs_psd, RealSymmetricMatrixSpace.coe_abs] using
    (PositiveSemidefiniteCone.coe_pow (abs_psd X) p)

/-- A real symmetric matrix and its matrix absolute value have squares with the same ordered eigenvalues. -/
private theorem square_eigenvalues_eq_abs_psd_square_eigenvalues
    (H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).eigenvalues =
      ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real).eigenvalues := by
  -- The matrices `H²` and `|H|²` coincide because `H` is self-adjoint and
  -- `|H|² = Hᵀ H = H²`.
  have hmat : (((H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = ((abs_psd_pow H (2 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) := by
    calc
      (((H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = (H : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) := by
        simp [RealSymmetricMatrixSpace.coe_pow, pow_two]
      _ = star (H : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) := by
        rw [show star (H : Matrix (Fin n) (Fin n) ℝ) = (H : Matrix (Fin n) (Fin n) ℝ) by
          exact ((mem_iff_isSymm.mp H.property).isHermitian_of_real).eq]
      _ = (CFC.abs (H : Matrix (Fin n) (Fin n) ℝ)) ^ (2 : ℝ≥0) := by
        simpa using (CFC.abs_nnrpow_two (H : Matrix (Fin n) (Fin n) ℝ)).symm
      _ = ((abs_psd_pow H (2 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) := by
        rw [abs_psd_pow_coe_eq_ambient_abs_nnrpow]
  exact
    (((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).eigenvalues_eq_eigenvalues_iff
      ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real)).2 <| by
        simp [hmat]

/-- Symmetry identifies each mixed trace summand with the transposed sandwich trace. -/
private theorem mixed_trace_term_eq_sandwich_trace_term
    (k p : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    mixed_trace_term k p X H = sandwich_trace_term k p X H := by
  -- Expand both trace formulas and use symmetry to align the factor order.
  simp [mixed_trace_term, sandwich_trace_term, Matrix.mul_assoc,
    RealSymmetricMatrixSpace.coe_pow, (mem_iff_isSymm.mp X.property).eq,
    (mem_iff_isSymm.mp H.property).eq]

/-- In the orthogonal eigenbasis of a real symmetric matrix, its natural power is diagonal
with the corresponding powers of its ordered eigenvalues. -/
private theorem conjugatedNatPower_eq_diagonalPow
    (m : ℕ) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
    star (U : Matrix (Fin n) (Fin n) ℝ) * (((X ^ m : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) * (U : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i) ^ m) := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
  have hdiag :
      ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) ((X : Matrix (Fin n) (Fin n) ℝ)) =
        Matrix.diagonal (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues) := by
    -- Move `X` into its fixed eigenbasis once, so later power rewrites stay purely diagonal.
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using
      ((mem_iff_isSymm.mp X.property).isHermitian_of_real).conjStarAlgAut_star_eigenvectorUnitary
  calc
    star (U : Matrix (Fin n) (Fin n) ℝ) * (((X ^ m : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) * (U : Matrix (Fin n) (Fin n) ℝ)
        = ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) (((X ^ m : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) := by
            simp [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    _ = (((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) ((X : Matrix (Fin n) (Fin n) ℝ))) ^ m := by
          rw [show (((X ^ m : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = (X : Matrix (Fin n) (Fin n) ℝ) ^ m by
            simp [RealSymmetricMatrixSpace.coe_pow]]
          rw [map_pow]
    _ = (Matrix.diagonal (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues)) ^ m := by
          rw [hdiag]
    _ = Matrix.diagonal (fun i => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i) ^ m) := by
          exact Matrix.diagonal_pow (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues) m

/-- In the orthogonal eigenbasis of a real symmetric matrix, its matrix absolute value is
diagonal with the absolute values of the eigenvalues in that basis. -/
private theorem conjugatedAbs_eq_diagonalAbsEigenvalues
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
    star (U : Matrix (Fin n) (Fin n) ℝ) * (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) * (U : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i => |((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i|) := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
  have habs_cfc : CFC.abs (X : Matrix (Fin n) (Fin n) ℝ) = ((mem_iff_isSymm.mp X.property).isHermitian_of_real).cfc (fun x => |x|) := by
    -- Rewrite the absolute value as the Hermitian functional calculus so the spectral theorem can
    -- evaluate it entrywise on the ordered eigenvalue list.
    rw [CFC.abs_eq_cfc_norm (X : Matrix (Fin n) (Fin n) ℝ) (ha := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).isSelfAdjoint), ((mem_iff_isSymm.mp X.property).isHermitian_of_real).cfc_eq]
    simp [Real.norm_eq_abs]
  rw [habs_cfc, Matrix.IsHermitian.cfc]
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_symm_apply,
    Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U).symm_apply_apply
      (Matrix.diagonal (fun i => |((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i|))

/-- A positive natural power of the matrix absolute value is diagonal in the original
orthogonal eigenbasis with the corresponding powers of the absolute eigenvalues. -/
private theorem conjugatedAbsNatPower_eq_diagonalAbsPow
    (m : ℕ) (hm : 0 < m) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
    star (U : Matrix (Fin n) (Fin n) ℝ) * (((abs_psd_pow X (m : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) * (U : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i => |((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i| ^ m) := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
  have hpow :
      (((abs_psd_pow X (m : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ m := by
    -- Convert the cone power back to the ambient absolute value and use that positive nat-cast
    -- exponents agree with ordinary matrix powers on nonnegative Hermitian matrices.
    calc
      (((abs_psd_pow X (m : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))
          = ((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (m : ℝ≥0)) := by
              simpa using abs_psd_pow_coe_eq_ambient_abs_nnrpow X (m : ℝ≥0)
      _ = ((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (m : ℝ)) := by
            rw [CFC.nnrpow_eq_rpow (show 0 < (m : ℝ≥0) by exact_mod_cast hm)]
            change (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ ((m : ℕ) : ℝ) = (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (m : ℝ)
            rfl
      _ = (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ m := by
            simpa using CFC.rpow_natCast (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) m (CFC.abs_nonneg (X : Matrix (Fin n) (Fin n) ℝ))
  have habsdiag :
      ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) =
        Matrix.diagonal (fun i => |((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i|) := by
    -- Reuse the fixed eigenbasis of `X` for `|X|`, which is the stable diagonal surface needed
    -- both for the trace majorization and for the final spectral transport.
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using
      conjugatedAbs_eq_diagonalAbsEigenvalues X
  calc
    star (U : Matrix (Fin n) (Fin n) ℝ) * (((abs_psd_pow X (m : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) * (U : Matrix (Fin n) (Fin n) ℝ)
        = ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U))
            (((abs_psd_pow X (m : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) := by
              simp [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    _ = ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) ((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ m) := by
          rw [hpow]
    _ = (((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ))) ^ m := by
          rw [map_pow]
    _ = (Matrix.diagonal (fun i => |((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i|)) ^ m := by
          rw [habsdiag]
    _ = Matrix.diagonal (fun i => |((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i| ^ m) := by
          exact Matrix.diagonal_pow (fun i => |((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i|) m

/-- In the eigenbasis of `X`, the sandwich trace has diagonal weights
`λᵢ(X)^(k - 2 - p)` and `λⱼ(X)^p` on the conjugated direction. -/
private theorem sandwichTrace_eq_diagonalNatWeightedTrace
    (k p : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let q := k - 2 - p
    let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
    let K : Matrix (Fin n) (Fin n) ℝ := star (U : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)
    sandwich_trace_term k p X H =
      Matrix.trace
        (Matrix.diagonal (fun i => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i) ^ q) * K *
          Matrix.diagonal (fun j => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues j) ^ p) * K) := by
  let q := k - 2 - p
  let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
  let K : Matrix (Fin n) (Fin n) ℝ := star (U : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)
  have hleft :
      sandwich_trace_term k p X H =
        Matrix.trace
          ((((X ^ q : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * ((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
    -- Remove the transpose in the sandwich term by symmetry of `H`, `X^p`, and `X^q`.
    simp [sandwich_trace_term, q, Matrix.transpose_mul, Matrix.mul_assoc,
      RealSymmetricMatrixSpace.coe_pow, (mem_iff_isSymm.mp X.property).eq,
      (mem_iff_isSymm.mp H.property).eq]
  have hqdiag :
      ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) (((X ^ q : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) =
        Matrix.diagonal (fun i => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i) ^ q) := by
    -- The `q`th intrinsic power stays diagonal in the eigenbasis fixed by `X`.
    simpa [U, q, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using
      conjugatedNatPower_eq_diagonalPow q X
  have hpdiag :
      ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) (((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) =
        Matrix.diagonal (fun i => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i) ^ p) := by
    -- The same diagonalization applies to the `p`th intrinsic power.
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using
      conjugatedNatPower_eq_diagonalPow p X
  have hHconj : ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) (H : Matrix (Fin n) (Fin n) ℝ) = K := by
    -- The direction matrix is conjugated once and then reused on both sides of the weighted
    -- diagonal trace identity.
    simp [K, U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
  rw [hleft]
  calc
    Matrix.trace ((((X ^ q : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * ((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) * (H : Matrix (Fin n) (Fin n) ℝ))
        = Matrix.trace
            (((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U))
              ((((X ^ q : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * ((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) *
                (H : Matrix (Fin n) (Fin n) ℝ))) := by
              symm
              exact
                Matrix.trace_map
                  ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U))
                  ((((X ^ q : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * ((X ^ p : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) *
                    (H : Matrix (Fin n) (Fin n) ℝ))
    _ = Matrix.trace
          (Matrix.diagonal (fun i => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues i) ^ q) * K *
            Matrix.diagonal (fun j => (((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues j) ^ p) * K) := by
          -- Evaluate the conjugated product factorwise after both powers of `X` have been put on
          -- the diagonal.
          simp_rw [map_mul]
          rw [hqdiag, hpdiag]
          simp [hHconj, K, U, Matrix.mul_assoc]

/-- For `3 ≤ k` and `p < k - 1`, the sandwich trace is bounded above by the ordered
eigenvalue pairing of the absolute-value cone power and the squared direction. -/
private theorem sandwich_trace_term_le_abs_psd_power_pairing
    (k p : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (hk : 3 ≤ k) (hp : p ∈ Finset.range (k - 1)) :
    sandwich_trace_term k p X H ≤ abs_psd_power_pairing k X H := by
  let q : ℕ := k - 2 - p
  let U : Matrix.unitaryGroup (Fin n) ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvectorUnitary
  let K : Matrix (Fin n) (Fin n) ℝ := star (U : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := ((mem_iff_isSymm.mp X.property).isHermitian_of_real).eigenvalues
  let lamAbs : Fin n → ℝ := fun i => |lam i|
  have hp_lt : p < k - 1 := Finset.mem_range.mp hp
  have hp_le : p ≤ k - 2 := by
    omega
  have hsum_nat : p + q = k - 2 := by
    dsimp [q]
    exact Nat.add_sub_of_le hp_le
  have hk_sub_pos : 0 < k - 2 := by
    omega
  have hK : Matrix.transpose K = K := by
    -- The conjugated direction stays symmetric in the fixed eigenbasis of `X`.
    exact (Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_conjTranspose_mul_mul (U : Matrix (Fin n) (Fin n) ℝ) ((mem_iff_isSymm.mp H.property).isHermitian_of_real))).eq
  have hsandwich :
      sandwich_trace_term k p X H =
        Matrix.trace
          (Matrix.diagonal (fun i => lam i ^ q) * K * Matrix.diagonal (fun j => lam j ^ p) * K) := by
    -- Rewrite the source term in the fixed eigenbasis once so only scalar weight estimates remain.
    simpa [q, U, K, lam] using sandwichTrace_eq_diagonalNatWeightedTrace k p X H
  have hmixed_sum :
      Matrix.trace
          (Matrix.diagonal (fun i => lam i ^ q) * K * Matrix.diagonal (fun j => lam j ^ p) * K) =
        ∑ i : Fin n, ∑ j : Fin n, lam i ^ q * (K i j) ^ (2 : ℕ) * lam j ^ p := by
    -- Expand the diagonal trace entrywise into a weighted square sum.
    simpa using
      Matrix.trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
        (fun i => lam i ^ q)
        (fun j => lam j ^ p)
        K (show K.IsSymm from hK)
  have habs_weighted :
      ∑ i : Fin n, ∑ j : Fin n, lam i ^ q * (K i j) ^ (2 : ℕ) * lam j ^ p
        ≤
          ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ q * (K i j) ^ (2 : ℕ) * lamAbs j ^ p := by
    -- Replace each signed scalar weight by its absolute-value majorant before invoking the PSD
    -- weighted-square inequality.
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    have hsq_nonneg : 0 ≤ (K i j) ^ (2 : ℕ) := by
      positivity
    have hpow_abs_i : |lam i ^ q| = lamAbs i ^ q := by
      simp [lamAbs, abs_pow]
    have hpow_abs_j : |lam j ^ p| = lamAbs j ^ p := by
      simp [lamAbs, abs_pow]
    have habs :
        |lam i ^ q * (K i j) ^ (2 : ℕ) * lam j ^ p|
          = lamAbs i ^ q * (K i j) ^ (2 : ℕ) * lamAbs j ^ p := by
      rw [abs_mul, abs_mul, abs_of_nonneg hsq_nonneg, hpow_abs_i, hpow_abs_j]
    exact le_trans (le_abs_self _) (by rw [habs])
  have hlam_nonneg : ∀ i : Fin n, 0 ≤ lamAbs i := by
    intro i
    exact _root_.abs_nonneg _
  have habs_power :
      ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ q * (K i j) ^ (2 : ℕ) * lamAbs j ^ p
        ≤
          ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ (k - 2) * (K i j) ^ (2 : ℕ) := by
    -- Apply the scalar power inequality on the nonnegative absolute eigenvalue list.
    have hweighted :=
      Matrix.sum_mixed_rpow_mul_sq_le
        (p := (p : ℝ≥0))
        (q := (q : ℝ≥0))
        (show K.IsSymm from hK) hlam_nonneg
    have hweighted_nat :
        ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ q * (K i j) ^ (2 : ℕ) * lamAbs j ^ p
          ≤
            ∑ i : Fin n, ∑ j : Fin n,
              lamAbs i ^ ((((p : ℕ) : ℝ≥0) + ((q : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * (K i j) ^ (2 : ℕ) := by
      simpa [lamAbs, Real.rpow_natCast] using hweighted
    have hsum_real :
        ((((p : ℕ) : ℝ≥0) + ((q : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = ((k - 2 : ℕ) : ℝ) := by
      have hsum_cast_nat : ((p + q : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      simpa using hsum_cast_nat
    calc
      ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ q * (K i j) ^ (2 : ℕ) * lamAbs j ^ p
          ≤
            ∑ i : Fin n, ∑ j : Fin n,
              lamAbs i ^ ((((p : ℕ) : ℝ≥0) + ((q : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * (K i j) ^ (2 : ℕ) :=
            hweighted_nat
      _ =
        ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ (k - 2) * (K i j) ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [hsum_real, Real.rpow_natCast]
  have hpair_sum :
      Matrix.trace (Matrix.diagonal (fun i => lamAbs i ^ (k - 2)) * K * K) =
        ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ (k - 2) * (K i j) ^ (2 : ℕ) := by
    -- Expand the pure power-weighted trace in the same eigenbasis.
    calc
      Matrix.trace (Matrix.diagonal (fun i => lamAbs i ^ (k - 2)) * K * K)
          =
        Matrix.trace
          (Matrix.diagonal (fun i => lamAbs i ^ (k - 2)) * K *
            Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) * K) := by
              simp [Matrix.mul_assoc]
      _ =
        ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ (k - 2) * (K i j) ^ (2 : ℕ) * (1 : ℝ) := by
          simpa using
            Matrix.trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
              (fun i => lamAbs i ^ (k - 2))
              (fun _ : Fin n => (1 : ℝ))
              K (show K.IsSymm from hK)
      _ =
        ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ (k - 2) * (K i j) ^ (2 : ℕ) := by
          simp
  have hpair_trace :
      Matrix.trace (Matrix.diagonal (fun i => lamAbs i ^ (k - 2)) * K * K) =
        ⟪((abs_psd X) ^ (((k - 2 : ℕ) : ℝ≥0) : ℝ≥0) : 𝕊^n₊), H ^ (2 : ℕ)⟫_F := by
    let A : Matrix (Fin n) (Fin n) ℝ :=
      ((((abs_psd X) ^ (((k - 2 : ℕ) : ℝ≥0) : ℝ≥0) : 𝕊^n₊) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)
    have hdiag_abs_pow :
        star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ) =
          Matrix.diagonal (fun i => lamAbs i ^ (k - 2)) := by
      -- The total positive exponent `k - 2` keeps `|X|^(k-2)` on the same diagonal surface.
      simpa [A, U, lam, lamAbs] using
        conjugatedAbsNatPower_eq_diagonalAbsPow (k - 2) hk_sub_pos X
    have hpow_symm :
        Matrix.transpose A = A := by
      simpa [A] using
        (mem_iff_isSymm.mp (((abs_psd X) ^ (((k - 2 : ℕ) : ℝ≥0) : ℝ≥0) : 𝕊^n₊) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).eq
    -- Translate the diagonal pure-power trace back to the Frobenius pairing with `|X|^(k-2)`.
    calc
      Matrix.trace (Matrix.diagonal (fun i => lamAbs i ^ (k - 2)) * K * K)
          = Matrix.trace
              (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ) * K * K) := by
                  rw [hdiag_abs_pow]
      _ = Matrix.trace
            (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (H : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) := by
                have hUK : (U : Matrix (Fin n) (Fin n) ℝ) * K = (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) := by
                  have hUK' :
                      (U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * ((H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ))) =
                        (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) := by
                    have hcancel : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
                      exact Unitary.coe_mul_star_self U
                    calc
                      (U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * ((H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)))
                          = ((U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ)) * ((H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) := by
                              rw [Matrix.mul_assoc]
                      _ = (1 : Matrix (Fin n) (Fin n) ℝ) * ((H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) := by
                            exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M * ((H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ))) hcancel
                      _ = (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) := by
                            simp
                  simpa [K, Matrix.mul_assoc] using hUK'
                calc
                  Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ) * K * K)
                      = Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * A * ((U : Matrix (Fin n) (Fin n) ℝ) * K) * K) := by
                          simp [Matrix.mul_assoc]
                  _ = Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * A * ((H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) * K) := by
                        rw [hUK]
                  _ = Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) * K) := by
                        simp [Matrix.mul_assoc]
                  _ = Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (H : Matrix (Fin n) (Fin n) ℝ) * ((U : Matrix (Fin n) (Fin n) ℝ) * K)) := by
                        simp [Matrix.mul_assoc]
                  _ = Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (H : Matrix (Fin n) (Fin n) ℝ) * ((H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ))) := by
                        rw [hUK]
                  _ = Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (H : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) := by
                        simp [Matrix.mul_assoc]
      _ = Matrix.trace
            (A * (H : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ)) := by
                simpa only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose,
                  Matrix.conjTranspose_eq_transpose_of_trivial] using
                  (Matrix.trace_eq_trace_orthogonal_conj (A * (H : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ))
                    (U : Matrix (Fin n) (Fin n) ℝ) U.property).symm
      _ = ⟪((abs_psd X) ^ (((k - 2 : ℕ) : ℝ≥0) : ℝ≥0) : 𝕊^n₊), H ^ (2 : ℕ)⟫_F := by
            rw [RealSymmetricMatrixSpace.frobeniusInner_def, hpow_symm]
            simp [A, RealSymmetricMatrixSpace.coe_pow, pow_two, Matrix.mul_assoc]
  -- Chain the diagonal trace rewrite, the absolute-value majorization, and the PSD eigenvalue
  -- pairing bound in the fixed eigenbasis.
  calc
    sandwich_trace_term k p X H
        = Matrix.trace
            (Matrix.diagonal (fun i => lam i ^ q) * K * Matrix.diagonal (fun j => lam j ^ p) * K) :=
          hsandwich
    _ = ∑ i : Fin n, ∑ j : Fin n, lam i ^ q * (K i j) ^ (2 : ℕ) * lam j ^ p := hmixed_sum
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ q * (K i j) ^ (2 : ℕ) * lamAbs j ^ p :=
          habs_weighted
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, lamAbs i ^ (k - 2) * (K i j) ^ (2 : ℕ) := habs_power
    _ = Matrix.trace (Matrix.diagonal (fun i => lamAbs i ^ (k - 2)) * K * K) := hpair_sum.symm
    _ = ⟪((abs_psd X) ^ (((k - 2 : ℕ) : ℝ≥0) : ℝ≥0) : 𝕊^n₊), H ^ (2 : ℕ)⟫_F := hpair_trace
    _ ≤ abs_psd_power_pairing k X H := by
          simpa only [abs_psd_power_pairing, abs_psd_pow] using
            (RealSymmetricMatrixSpace.nnrpow_frobenius_square_le_eigenvalue_pairing
              ((((k - 2 : ℕ) : ℝ≥0) : ℝ≥0))
              (abs_psd X) H)


/-- The ordered eigenvalue list of a positive natural cone power of the matrix absolute
value is the corresponding entrywise power of its ordered eigenvalue list. -/
private theorem absPsdPowOrderedEigenvalues_eq_ambientAbsEigenvaluesPow
    (m : ℕ) (hm : 0 < m) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
    ((mem_iff_isSymm.mp (abs_psd_pow X (m : ℝ≥0)).property).isHermitian_of_real).eigenvalues₀ =
      fun i ↦
        ((Matrix.nonneg_iff_posSemidef.mp
            (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues (e i)) ^ m := by
  let A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := abs_psd_pow X (m : ℝ≥0)
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
  let d : Fin n → ℝ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues
  let d₀ : Fin (Fintype.card (Fin n)) → ℝ := fun i ↦ d (e i)
  have hd₀_eq (i : Fin (Fintype.card (Fin n))) :
      d₀ i = ((mem_iff_isSymm.mp (abs_psd_pow X 1).property).isHermitian_of_real).eigenvalues₀ i := by
    -- Reindex the already settled `m = 1` absolute-eigenvalue identity to the ordered surface.
    have hi := congrFun (abs_psd_eigenvalues_eq_ambient_abs_eigenvalues X) (e i)
    simpa [d₀, d, e, Matrix.IsHermitian.eigenvalues] using
      hi.symm
  have hd₀_antitone : Antitone d₀ := by
    -- The ordered absolute eigenvalue list is antitone because it is exactly the `eigenvalues₀`
    -- list of the positive-semidefinite matrix `|X|`.
    intro i j hij
    rw [hd₀_eq i, hd₀_eq j]
    exact ((mem_iff_isSymm.mp (abs_psd_pow X 1).property).isHermitian_of_real).eigenvalues₀_antitone hij
  have hd₀_nonneg (i : Fin (Fintype.card (Fin n))) : 0 ≤ d₀ i := by
    -- Every ambient absolute eigenvalue is nonnegative.
    exact
      (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).eigenvalues_nonneg (e i)
  have hd₀pow_antitone : Antitone (fun i : Fin (Fintype.card (Fin n)) ↦ d₀ i ^ m) := by
    -- Raising a nonnegative antitone list to a natural power preserves the order.
    intro i j hij
    exact pow_le_pow_left₀ (hd₀_nonneg j) (hd₀_antitone hij) m
  have habs_one :
      (((abs_psd_pow X (1 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = CFC.abs (X : Matrix (Fin n) (Fin n) ℝ) := by
    -- The exponent-one cone power is exactly the ambient absolute value.
    calc
      (((abs_psd_pow X (1 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))
          = ((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (1 : ℝ≥0)) := by
              simpa using abs_psd_pow_coe_eq_ambient_abs_nnrpow X (1 : ℝ≥0)
      _ = CFC.abs (X : Matrix (Fin n) (Fin n) ℝ) := by
            simpa using (CFC.nnrpow_one (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)))
  have hAeq_cfc :
      (((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = cfc (fun x : ℝ ↦ x ^ m) (((abs_psd_pow X 1 : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) := by
    calc
      (((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ m := by
        -- Convert the cone power back to the ambient matrix power of `CFC.abs X`.
        calc
          (((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) = ((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (m : ℝ≥0)) := by
            simpa [A] using abs_psd_pow_coe_eq_ambient_abs_nnrpow X (m : ℝ≥0)
          _ = ((CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (m : ℝ)) := by
            rw [CFC.nnrpow_eq_rpow (show 0 < (m : ℝ≥0) by exact_mod_cast hm)]
            change (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ ((m : ℕ) : ℝ) = (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ (m : ℝ)
            rfl
          _ = (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) ^ m := by
            simpa using CFC.rpow_natCast (CFC.abs (X : Matrix (Fin n) (Fin n) ℝ)) m (CFC.abs_nonneg (X : Matrix (Fin n) (Fin n) ℝ))
      _ = ((((abs_psd_pow X (1 : ℝ≥0) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) ^ m) := by
            rw [habs_one]
      _ = cfc (fun x : ℝ ↦ x ^ m) (((abs_psd_pow X 1 : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) := by
            symm
            exact cfc_pow_id (((abs_psd_pow X 1 : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) m
              (ha := ((mem_iff_isSymm.mp (abs_psd_pow X 1).property).isHermitian_of_real).isSelfAdjoint)
  have hchar :
      (((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).charpoly =
        ∏ i : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (d₀ i ^ m)) := by
    -- Compute the characteristic polynomial through the functional calculus description and then
    -- reindex the product to the ordered `eigenvalues₀` index type.
    calc
      (((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).charpoly
          = (cfc (fun x : ℝ ↦ x ^ m) (((abs_psd_pow X 1 : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))).charpoly := by
        rw [← hAeq_cfc]
      _ = ∏ i : Fin n, (Polynomial.X - Polynomial.C ((((mem_iff_isSymm.mp (abs_psd_pow X 1).property).isHermitian_of_real).eigenvalues i) ^ m)) := by
            simpa using!
              ((mem_iff_isSymm.mp (abs_psd_pow X 1).property).isHermitian_of_real).charpoly_cfc_eq (fun x : ℝ ↦ x ^ m)
      _ = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i ^ m)) := by
            exact congrArg
              (fun f : Fin n → ℝ ↦ ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i ^ m)))
              (abs_psd_eigenvalues_eq_ambient_abs_eigenvalues X)
      _ = ∏ i : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (d₀ i ^ m)) := by
            symm
            simpa [d₀] using
              (Equiv.prod_comp e (fun i : Fin n ↦ Polynomial.X - Polynomial.C (d i ^ m)))
  have hprod_ne :
      ∏ i : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (d₀ i ^ m)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Polynomial.X_sub_C_ne_zero (d₀ i ^ m))
  have hroots :
      (((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).charpoly.roots =
        Multiset.map (RCLike.ofReal ∘ fun i : Fin (Fintype.card (Fin n)) ↦ d₀ i ^ m)
          Finset.univ.val := by
    -- Rewrite the characteristic polynomial roots directly to the powered ordered list before
    -- invoking the canonical sorted-root normal form.
    rw [hchar, Polynomial.roots_prod _ Finset.univ hprod_ne]
    simp_rw [Polynomial.roots_X_sub_C]
    simpa [Function.comp_def] using
      (Multiset.bind_singleton
        (s := Finset.univ.val)
        (f := fun i : Fin (Fintype.card (Fin n)) ↦ RCLike.ofReal (d₀ i ^ m)))
  have hsort :
      ((((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun i : Fin (Fintype.card (Fin n)) ↦ d₀ i ^ m) := by
    -- The diagonal target list is already ordered, so sorting the explicit root multiset returns
    -- the same `List.ofFn`.
    rw [hroots]
    let l : List ℝ := List.ofFn (fun i : Fin (Fintype.card (Fin n)) ↦ d₀ i ^ m)
    have hl_multiset :
        (Multiset.map (RCLike.ofReal ∘ fun i : Fin (Fintype.card (Fin n)) ↦ d₀ i ^ m)
          Finset.univ.val).map (RCLike.re : ℝ → ℝ) = (l : Multiset ℝ) := by
      -- Expand the root multiset to the underlying multiset of the explicit ordered list.
      simp [l, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    have hl_sorted : l.SortedGE := by
      -- Record the powered list as a genuinely sorted list before converting to the pairwise
      -- predicate expected by `mergeSort`.
      simpa [l] using hd₀pow_antitone.sortedGE_ofFn
    have hl_pairwise :
        l.Pairwise (fun a b : ℝ ↦ decide (b ≤ a) = true) := by
      -- Express the antitone powered list in the exact decidable relation expected by
      -- `List.mergeSort_of_pairwise`.
      simpa [decide_eq_true_eq] using hl_sorted.pairwise
    rw [hl_multiset]
    simpa [l, Multiset.coe_sort] using List.mergeSort_of_pairwise hl_pairwise
  -- Compare the canonical sorted-root description of `eigenvalues₀` with the explicit powered
  -- absolute-eigenvalue list.
  rw [← List.ofFn_inj]
  calc
    List.ofFn ((mem_iff_isSymm.mp A.property).isHermitian_of_real).eigenvalues₀
        = ((((A : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).charpoly.roots.map RCLike.re).sort (· ≥ ·) := by
            symm
            exact ((mem_iff_isSymm.mp A.property).isHermitian_of_real).sort_roots_charpoly_eq_eigenvalues₀
    _ = List.ofFn (fun i : Fin (Fintype.card (Fin n)) ↦ d₀ i ^ m) := hsort

/-- For a positive natural exponent, the eigenvalues of the absolute-value cone power
are the entrywise powers of the ambient absolute eigenvalues. -/
private theorem abs_psd_pow_eigenvalues_eq_ambient_abs_eigenvalues_pow
    (m : ℕ) (hm : 0 < m) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ((mem_iff_isSymm.mp (abs_psd_pow X (m : ℝ≥0)).property).isHermitian_of_real).eigenvalues =
      fun i ↦
        ((Matrix.nonneg_iff_posSemidef.mp
            (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ m := by
  -- At exponent zero the nonunital cone power gives zero. The spectral rewrite uses a positive exponent.
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
  have hordered := absPsdPowOrderedEigenvalues_eq_ambientAbsEigenvaluesPow m hm X
  funext i
  have hi := congrFun hordered (e.symm i)
  -- Move from the ordered `eigenvalues₀` surface back to the `Fin n` indexing.
  simpa [e, Matrix.IsHermitian.eigenvalues] using hi

/-- For `3 ≤ k`, the cone-power pairing equals the pairing of the `(k - 2)`nd powers of
the ordered absolute eigenvalues of `X` and the squared absolute eigenvalues of `H`. -/
private theorem abs_psd_power_pairing_eq_abs_eigenvalue_pairing
    (k : ℕ) (hk : 3 ≤ k) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    abs_psd_power_pairing k X H = abs_eigenvalue_pairing k X H := by
  -- The mixed-term branch only arises for `k ≥ 2`, so the `X`-side cone power has positive
  -- exponent exactly when `k ≥ 3`, and only that strictly positive branch can use the corrected
  -- cone-power spectral rewrite.
  have hk_sub_pos : 0 < k - 2 := by
    omega
  -- Rewrite the `X` and `H` factors separately so the final sum is pointwise identical.
  have hXpow := abs_psd_pow_eigenvalues_eq_ambient_abs_eigenvalues_pow (k - 2) hk_sub_pos X
  have hHpow : ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real).eigenvalues =
      fun i ↦
        ((Matrix.nonneg_iff_posSemidef.mp
            (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (2 : ℕ) :=
    abs_psd_pow_eigenvalues_eq_ambient_abs_eigenvalues_pow 2 (by decide) H
  have hHsq := square_eigenvalues_eq_abs_psd_square_eigenvalues H
  unfold abs_psd_power_pairing abs_eigenvalue_pairing
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hHsq_i : ((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).eigenvalues i = ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real).eigenvalues i :=
    congrFun hHsq i
  have hXpow_i :
      ((mem_iff_isSymm.mp (abs_psd_pow X (((k - 2 : ℕ) : ℝ≥0))).property).isHermitian_of_real).eigenvalues i =
        ((Matrix.nonneg_iff_posSemidef.mp
            (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (k - 2) :=
    congrFun hXpow i
  have hHpow_i :
      ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real).eigenvalues i =
        ((Matrix.nonneg_iff_posSemidef.mp
            (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (2 : ℕ) :=
    congrFun hHpow i
  calc
    ((mem_iff_isSymm.mp (abs_psd_pow X (((k - 2 : ℕ) : ℝ≥0))).property).isHermitian_of_real).eigenvalues i *
        ((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).eigenvalues i
      = ((mem_iff_isSymm.mp (abs_psd_pow X (((k - 2 : ℕ) : ℝ≥0))).property).isHermitian_of_real).eigenvalues i *
          ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real).eigenvalues i := by
            exact congrArg
              (fun t ↦ ((mem_iff_isSymm.mp (abs_psd_pow X (((k - 2 : ℕ) : ℝ≥0))).property).isHermitian_of_real).eigenvalues i * t) hHsq_i
    _ = (((Matrix.nonneg_iff_posSemidef.mp
            (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (k - 2)) *
          (((Matrix.nonneg_iff_posSemidef.mp
              (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (2 : ℕ)) := by
            rw [hXpow_i, hHpow_i]

/-- Each mixed trace summand of the Hessian is bounded by the ordered absolute-eigenvalue pairing. -/
private theorem mixed_trace_term_le_abs_eigenvalue_pairing
    (k p : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (hp : p ∈ Finset.range (k - 1)) :
    mixed_trace_term k p X H ≤ abs_eigenvalue_pairing k X H := by
  have hk2 : 2 ≤ k := by
    have hp_lt : p < k - 1 := Finset.mem_range.mp hp
    omega
  rcases eq_or_lt_of_le hk2 with hk_eq | hk_lt
  · -- When `k = 2`, the single mixed summand is exactly `trace (H^2)` and the `X`-dependence
    -- disappears, so the comparison closes by the already stabilized square-eigenvalue rewrite.
    subst hk_eq
    have hp0 : p = 0 := by
      have hp_lt : p < 1 := by simpa using (Finset.mem_range.mp hp)
      omega
    subst hp0
    have hmixed_trace :
        mixed_trace_term 2 0 X H = Matrix.trace (((H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) := by
      -- The `k = 2` mixed term collapses to the trace of the symmetric square `H^2`.
      simp [mixed_trace_term, RealSymmetricMatrixSpace.coe_pow, pow_two,
        (mem_iff_isSymm.mp X.property).eq, (mem_iff_isSymm.mp H.property).eq]
    have htrace_sum :
        Matrix.trace (((H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) =
          ∑ i : Fin n, ((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).eigenvalues i := by
      -- Hermitian trace equals the sum of ordered eigenvalues.
      simpa using ((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).trace_eq_sum_eigenvalues
    have hHsq := square_eigenvalues_eq_abs_psd_square_eigenvalues H
    have hHpow : ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real).eigenvalues =
        fun i ↦
          ((Matrix.nonneg_iff_posSemidef.mp
              (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (2 : ℕ) :=
      abs_psd_pow_eigenvalues_eq_ambient_abs_eigenvalues_pow 2 (by decide) H
    calc
      mixed_trace_term 2 0 X H = Matrix.trace (((H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) := hmixed_trace
      _ = ∑ i : Fin n, ((mem_iff_isSymm.mp (H ^ (2 : ℕ) : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).property).isHermitian_of_real).eigenvalues i := htrace_sum
      _ = ∑ i : Fin n, ((mem_iff_isSymm.mp (abs_psd_pow H (2 : ℝ≥0)).property).isHermitian_of_real).eigenvalues i := by
            simpa using congrArg (fun f : Fin n → ℝ ↦ ∑ i : Fin n, f i) hHsq
      _ = ∑ i : Fin n,
            ((Matrix.nonneg_iff_posSemidef.mp
                (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact congrFun hHpow i
      _ = abs_eigenvalue_pairing 2 X H := by
            unfold abs_eigenvalue_pairing
            simp
      _ ≤ abs_eigenvalue_pairing 2 X H := by
            exact le_rfl
  · have hk3 : 3 ≤ k := by
      omega
    calc
      mixed_trace_term k p X H = sandwich_trace_term k p X H := by
        exact mixed_trace_term_eq_sandwich_trace_term k p X H
      _ ≤ abs_psd_power_pairing k X H := by
        exact sandwich_trace_term_le_abs_psd_power_pairing k p X H hk3 hp
      _ = abs_eigenvalue_pairing k X H := by
        exact abs_psd_power_pairing_eq_abs_eigenvalue_pairing k hk3 X H

/-- The sum of mixed trace terms is bounded above by `k - 1` times the ordered
absolute-eigenvalue pairing. -/
private theorem range_sum_mixed_trace_terms_le_abs_eigenvalue_pairing
    (k : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (Finset.range (k - 1)).sum (fun p ↦ mixed_trace_term k p X H) ≤
      ((k - 1 : ℕ) : ℝ) * abs_eigenvalue_pairing k X H := by
  -- Sum the pointwise bound over the finite range from Proposition 6.33.
  calc
    (Finset.range (k - 1)).sum (fun p ↦ mixed_trace_term k p X H)
        ≤ (Finset.range (k - 1)).sum (fun _ ↦ abs_eigenvalue_pairing k X H) := by
            refine Finset.sum_le_sum ?_
            intro p hp
            exact mixed_trace_term_le_abs_eigenvalue_pairing k p X H hp
    _ = ((k - 1 : ℕ) : ℝ) * abs_eigenvalue_pairing k X H := by
          simp

/-- For any natural degree `k`, the Hessian of `X ↦ trace (X^k)` on the real symmetric
Frobenius space, evaluated on two copies of `H`, is at most `k(k - 1)` times
the ordered pairing of the `(k - 2)`nd powers of the eigenvalues of `CFC.abs X`
with the squared eigenvalues of `CFC.abs H`. -/
public theorem iteratedFDeriv_two_powerTrace_le_absEigenvaluePairing
    (k : ℕ) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    iteratedFDeriv ℝ 2 (π[k] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X ![H, H] ≤
      (((k * (k - 1) : ℕ) : ℝ) *
        ∑ i : Fin n,
          (((Matrix.nonneg_iff_posSemidef.mp
              (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^
            (k - 2)) *
            (((Matrix.nonneg_iff_posSemidef.mp
                (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^
              (2 : ℕ))) := by
  rcases k with _ | k
  · -- The degree-zero trace power is constant, so its Hessian vanishes and the right-hand side
    -- carries the same zero prefactor.
    have hconst :
        (π[0] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) = fun _ : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ (n : ℝ) := by
      funext Y
      simp [RealSymmetricMatrixSpace.powerTrace_def]
    rw [hconst]
    simp [iteratedFDeriv_const_of_ne two_ne_zero]
  · have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
    -- Expand the Hessian into the mixed trace sum once the `k ≥ 1` side
    -- condition is available.
    have hfrobeniusSum :
        iteratedFDeriv ℝ 2 (π[k + 1] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X ![H, H] =
          (k + 1 : ℝ) * (Finset.range (k + 1 - 1)).sum
            (fun p ↦ sandwich_trace_term (k + 1) p X H) := by
      simpa only [sandwich_trace_term, Nat.cast_add, Nat.cast_one] using
        powerTrace_iteratedFDeriv_two_eq_frobenius_sum (k + 1) hk X H
    have hsandwichSum :
        (Finset.range (k + 1 - 1)).sum (fun p ↦ sandwich_trace_term (k + 1) p X H) =
          (Finset.range (k + 1 - 1)).sum (fun p ↦ mixed_trace_term (k + 1) p X H) := by
      -- Convert the sandwich trace to the local mixed-term owner one summand at
      -- a time so the already established pointwise estimate applies directly.
      refine Finset.sum_congr rfl ?_
      intro p hp
      exact (mixed_trace_term_eq_sandwich_trace_term (k + 1) p X H).symm
    have hfrobeniusMixed :
        iteratedFDeriv ℝ 2 (π[k + 1] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X ![H, H] =
          (k + 1 : ℝ) * (Finset.range (k + 1 - 1)).sum
            (fun p ↦ mixed_trace_term (k + 1) p X H) := by
      calc
        iteratedFDeriv ℝ 2 (π[k + 1] : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) X ![H, H]
            = (k + 1 : ℝ) * (Finset.range (k + 1 - 1)).sum
                (fun p ↦ sandwich_trace_term (k + 1) p X H) := hfrobeniusSum
        _ = (k + 1 : ℝ) * (Finset.range (k + 1 - 1)).sum
              (fun p ↦ mixed_trace_term (k + 1) p X H) := by
                rw [hsandwichSum]
    -- Multiply the uniform sum bound by the nonnegative prefactor `k + 1`.
    have hsum :
        (Finset.range (k + 1 - 1)).sum (fun p ↦ mixed_trace_term (k + 1) p X H) ≤
          ((k + 1 - 1 : ℕ) : ℝ) * abs_eigenvalue_pairing (k + 1) X H :=
      range_sum_mixed_trace_terms_le_abs_eigenvalue_pairing (k + 1) X H
    have hk_nonneg : 0 ≤ (k + 1 : ℝ) := by
      exact_mod_cast Nat.zero_le (k + 1)
    have hmul := mul_le_mul_of_nonneg_left hsum hk_nonneg
    refine hfrobeniusMixed.le.trans ?_
    calc
      (k + 1 : ℝ) * (Finset.range (k + 1 - 1)).sum
          (fun p ↦ mixed_trace_term (k + 1) p X H)
        ≤ (k + 1 : ℝ) * (((k + 1 - 1 : ℕ) : ℝ) * abs_eigenvalue_pairing (k + 1) X H) := hmul
      _ = (((((k + 1) * (k + 1 - 1) : ℕ) : ℝ) *
            ∑ i : Fin n,
              (((Matrix.nonneg_iff_posSemidef.mp
                  (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^
                (k + 1 - 2)) *
                (((Matrix.nonneg_iff_posSemidef.mp
                    (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^
                  (2 : ℕ)))) := by
            simp [abs_eigenvalue_pairing, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]

end RealSymmetricMatrixSpace
