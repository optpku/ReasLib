/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Differentiation of the trace of the matrix exponential

Cyclicity of trace reduces the derivative of each power-series term to a single
trace. A uniform factorial majorant on an interval justifies differentiating
the series along affine lines.
-/

public section

open NormedSpace
open scoped BigOperators Matrix.Norms.Frobenius RightActions

noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- Cyclicity of trace collapses the insertion sum for the derivative of a matrix power
to (m + 1) times Trace (H A^m). -/
theorem trace_sum_insertions
    [DecidableEq ι] (A H : Matrix ι ι ℝ) (m : ℕ) :
    Matrix.trace ((Finset.range (m + 1)).sum fun i ↦ A ^ (m - i) * H * A ^ i) =
      (m + 1 : ℝ) * Matrix.trace (H * A ^ m) := by
  -- Move the trace through the finite sum and show every summand has the same cyclic trace.
  rw [Matrix.trace_sum]
  have hsum :
      (Finset.range (m + 1)).sum (fun i ↦ Matrix.trace (A ^ (m - i) * H * A ^ i)) =
        (Finset.range (m + 1)).sum (fun _ ↦ Matrix.trace (H * A ^ m)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      Matrix.trace (A ^ (m - i) * H * A ^ i)
        = Matrix.trace ((A ^ i * A ^ (m - i)) * H) := by
            simpa [Matrix.mul_assoc] using Matrix.trace_mul_cycle (A ^ (m - i)) H (A ^ i)
      _ = Matrix.trace (H * (A ^ i * A ^ (m - i))) := by
            simpa using Matrix.trace_mul_comm (A ^ i * A ^ (m - i)) H
      _ = Matrix.trace (H * A ^ m) := by
            have hpow : A ^ i * A ^ (m - i) = A ^ m := by
              simpa [Nat.add_sub_of_le hi_le] using (pow_add A i (m - i)).symm
            simp [hpow]
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- The trace as a real continuous linear functional on square matrices
with the Frobenius norm. -/
@[expose] def traceCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap (n := ι) (α := ℝ) (R := ℝ)
    cont := (Matrix.traceLinearMap (n := ι) (α := ℝ) (R := ℝ)).continuous_of_finiteDimensional }

/-- Evaluating the continuous trace functional gives the ordinary matrix trace. -/
@[simp] theorem traceCLM_apply (M : Matrix ι ι ℝ) :
    traceCLM M = Matrix.trace M :=
  rfl

variable [DecidableEq ι]

/-- The factorial-weighted trace of the (m + 1)st power along the affine line
A + t • B has derivative Trace (B * (A + t • B)^m) / m!. -/
theorem hasDerivAt_trace_exp_term
    (A B : Matrix ι ι ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.trace ((A + s • B) ^ (m + 1)) / (Nat.factorial (m + 1) : ℝ))
      (Matrix.trace (B * (A + t • B) ^ m) / (Nat.factorial m : ℝ)) t := by
  let line : ℝ → Matrix ι ι ℝ := fun s ↦ A + s • B
  have hpow := hasFDerivAt_pow' (𝕜 := ℝ) (m + 1) (x := line t)
  have hpowLine :
      HasDerivAt
        (fun s : ℝ ↦ line s ^ (m + 1))
        ((Finset.range (m + 1)).sum fun i ↦ (line t) ^ (m - i) * B * (line t) ^ i)
        t := by
    have hline : HasDerivAt line B t := by
      -- The affine line `s ↦ A + s • B` has derivative equal to its direction `B`.
      simpa only [line, id_eq, one_smul] using! ((hasDerivAt_id t).smul_const B).const_add A
    -- Compose the ambient power derivative with the affine slice.
    have hcomp := hpow.comp_hasDerivAt t hline
    refine hcomp.congr_deriv ?_
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have htrace :
      HasDerivAt
        (fun s : ℝ ↦ Matrix.trace (line s ^ (m + 1)))
        ((Finset.range (m + 1)).sum fun i ↦ Matrix.trace ((line t) ^ (m - i) * B * (line t) ^ i))
        t := by
    -- Apply the bundled trace map to the differentiated power slice.
    have hcomp := (traceCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt t hpowLine
    refine hcomp.congr_deriv ?_
    change Matrix.trace (∑ i ∈ Finset.range (m + 1), line t ^ (m - i) * B * line t ^ i) = _
    exact Matrix.trace_sum _ _
  have hcollapse :
      ((Finset.range (m + 1)).sum fun i ↦ Matrix.trace ((line t) ^ (m - i) * B * (line t) ^ i)) =
        (m + 1 : ℝ) * Matrix.trace (B * (line t) ^ m) := by
    -- Cyclicity of trace collapses the insertion sum to `(m + 1)` copies of one term.
    simpa [line] using
      trace_sum_insertions (A := line t) (H := B) m
  have hscaled :
      HasDerivAt
        (fun s : ℝ ↦ (((Nat.factorial (m + 1) : ℕ) : ℝ)⁻¹) * Matrix.trace (line s ^ (m + 1)))
        ((((Nat.factorial (m + 1) : ℕ) : ℝ)⁻¹) *
          ((Finset.range (m + 1)).sum fun i ↦ Matrix.trace ((line t) ^ (m - i) * B * (line t) ^ i)))
        t := by
    -- Scale the derivative by the reciprocal factorial from the power-series coefficient.
    simpa [line, mul_comm, mul_assoc] using
      htrace.const_mul ((((Nat.factorial (m + 1) : ℕ) : ℝ)⁻¹))
  -- Rewrite the scaled derivative into the source-facing factorial denominator.
  convert hscaled using 1
  · ext s
    simp [line, div_eq_mul_inv, mul_comm]
  · simp [div_eq_mul_inv, hcollapse]
    field_simp
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- On (−1, 1), the absolute trace of B * (A + t • B)^m is bounded
by the norm of the trace map times ‖B‖ * ‖1‖ * (‖A‖ + ‖B‖)^m. -/
private theorem norm_trace_exp_term_le
    (A B : Matrix ι ι ℝ) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖Matrix.trace (B * (A + t • B) ^ m)‖ ≤
      (ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (traceCLM (ι := ι))) *
        ‖B‖ * ‖(1 : Matrix ι ι ℝ)‖ * (‖A‖ + ‖B‖) ^ m := by
  have ht_abs : |t| ≤ 1 := by
    exact (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  have hsmul_norm : ‖t • B‖ ≤ ‖B‖ := by
    rw [norm_smul]
    calc
      |t| * ‖B‖ ≤ 1 * ‖B‖ := by
        exact mul_le_mul_of_nonneg_right ht_abs (norm_nonneg _)
      _ = ‖B‖ := by ring
  have hline_norm : ‖A + t • B‖ ≤ ‖A‖ + ‖B‖ := by
    calc
      ‖A + t • B‖ ≤ ‖A‖ + ‖t • B‖ := norm_add_le _ _
      _ ≤ ‖A‖ + ‖B‖ := by gcongr
  have hradius_nonneg : 0 ≤ ‖A‖ + ‖B‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpow_bound : ‖(A + t • B) ^ m‖ ≤ ‖(1 : Matrix ι ι ℝ)‖ * (‖A‖ + ‖B‖) ^ m := by
    induction m with
    | zero =>
        simp
    | succ k ih =>
        calc
          ‖(A + t • B) ^ (k + 1)‖ = ‖(A + t • B) ^ k * (A + t • B)‖ := by
              rw [pow_succ]
          _ ≤ ‖(A + t • B) ^ k‖ * ‖A + t • B‖ := norm_mul_le _ _
          _ ≤ (‖(1 : Matrix ι ι ℝ)‖ * (‖A‖ + ‖B‖) ^ k) * ‖A + t • B‖ := by
              exact mul_le_mul_of_nonneg_right ih (norm_nonneg _)
          _ ≤ (‖(1 : Matrix ι ι ℝ)‖ * (‖A‖ + ‖B‖) ^ k) * (‖A‖ + ‖B‖) := by
              exact mul_le_mul_of_nonneg_left hline_norm
                (mul_nonneg (norm_nonneg _) (pow_nonneg hradius_nonneg _))
          _ = ‖(1 : Matrix ι ι ℝ)‖ * (‖A‖ + ‖B‖) ^ (k + 1) := by
              rw [pow_succ]
              ring
  -- First control the trace term by the operator norm of the trace functional.
  let C := ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (traceCLM (ι := ι))
  have hC : 0 ≤ C :=
    ContinuousLinearMap.opNorm_nonneg (σ₁₂ := RingHom.id ℝ) (traceCLM (ι := ι))
  calc
    ‖Matrix.trace (B * (A + t • B) ^ m)‖ ≤ C * ‖B * (A + t • B) ^ m‖ :=
      ContinuousLinearMap.le_opNorm (σ₁₂ := RingHom.id ℝ)
        (traceCLM (ι := ι)) (B * (A + t • B) ^ m)
    _ ≤ C * (‖B‖ * ‖(A + t • B) ^ m‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) hC
    _ ≤ C * (‖B‖ * (‖(1 : Matrix ι ι ℝ)‖ * (‖A‖ + ‖B‖) ^ m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_bound (norm_nonneg _)) hC
    _ = C * ‖B‖ * ‖(1 : Matrix ι ι ℝ)‖ * (‖A‖ + ‖B‖) ^ m := by ring

/-- The differentiated trace-exponential series along an affine line has a summable
uniform majorant on (−1, 1). -/
theorem exists_trace_exp_majorant
    (A B : Matrix ι ι ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ m t, t ∈ Set.Ioo (-1 : ℝ) 1 →
        ‖Matrix.trace (B * (A + t • B) ^ m) / ((Nat.factorial m) : ℝ)‖ ≤ u m := by
  let C : ℝ := ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (traceCLM (ι := ι)) *
    ‖B‖ * ‖(1 : Matrix ι ι ℝ)‖
  let u : ℕ → ℝ := fun m ↦ C * ((‖A‖ + ‖B‖) ^ m / ((Nat.factorial m) : ℝ))
  refine ⟨u, ?_, ?_⟩
  · have hpow :
        Summable (fun m : ℕ ↦ (‖A‖ + ‖B‖) ^ m / ((Nat.factorial m) : ℝ)) :=
      Real.summable_pow_div_factorial (‖A‖ + ‖B‖)
    -- The factorial-decaying scalar series remains summable after multiplying by the fixed
    -- trace/direction constant.
    simpa [u, C, mul_assoc] using hpow.mul_left C
  · intro m t ht
    have hfactorial_pos : 0 < ((Nat.factorial m) : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hmajorant :=
      norm_trace_exp_term_le (ι := ι) (A := A) (B := B) (m := m) ht
    -- Divide the raw norm estimate by the positive factorial coefficient only at the end.
    have hdiv :
        ‖Matrix.trace (B * (A + t • B) ^ m)‖ / ((Nat.factorial m) : ℝ) ≤
          C * ((‖A‖ + ‖B‖) ^ m / ((Nat.factorial m) : ℝ)) := by
      calc
      ‖Matrix.trace (B * (A + t • B) ^ m)‖ / ((Nat.factorial m) : ℝ)
        ≤ (C * (‖A‖ + ‖B‖) ^ m) / (Nat.factorial m : ℝ) :=
          div_le_div_of_nonneg_right hmajorant hfactorial_pos.le
      _ = C * ((‖A‖ + ‖B‖) ^ m / (Nat.factorial m : ℝ)) := by rw [mul_div_assoc]
    simpa [u, norm_div, Real.norm_natCast] using hdiv

/-- Along an affine line, the trace of the exponential is Trace 1 plus the series
of factorial-weighted traces of positive powers. -/
theorem trace_exp_eq_trace_one_add_tsum
    (A B : Matrix ι ι ℝ) (t : ℝ) :
    Matrix.trace (exp (A + t • B)) =
      Matrix.trace (1 : Matrix ι ι ℝ) +
        ∑' m : ℕ,
          Matrix.trace ((A + t • B) ^ (m + 1)) / ((Nat.factorial (m + 1)) : ℝ) := by
  let X : Matrix ι ι ℝ := A + t • B
  have hsum :
      Summable
        (fun m : ℕ ↦ Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • X ^ m)) := by
    -- The ambient exponential series stays summable after applying the continuous trace map.
    simpa [traceCLM_apply] using
      (expSeries_summable' (𝕂 := ℝ) X).mapL (traceCLM (ι := ι))
  have hexp :
      exp X = ∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • X ^ m := by
    simpa using
      (congrArg (fun f : Matrix ι ι ℝ → (Matrix ι ι ℝ) ↦ f X) (exp_eq_tsum (𝕂 := ℝ) (𝔸 := (Matrix ι ι ℝ))))
  -- Rewrite `trace (exp X)` as the trace of the exponential power series.
  calc
    Matrix.trace (exp (A + t • B))
      = Matrix.trace (exp X) := by
          simp [X]
    _ = Matrix.trace (∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • X ^ m) := by
          rw [hexp]
    _
      = ∑' m : ℕ, Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • X ^ m) := by
          simpa [traceCLM_apply] using
            (traceCLM (ι := ι)).map_tsum (expSeries_summable' (𝕂 := ℝ) X)
    _ = Matrix.trace (1 : Matrix ι ι ℝ) +
          ∑' m : ℕ, Matrix.trace (X ^ (m + 1)) / ((Nat.factorial (m + 1)) : ℝ) := by
          simpa [div_eq_mul_inv, Matrix.trace_smul, mul_comm, mul_left_comm, mul_assoc] using
            (hsum.sum_add_tsum_nat_add 1).symm

/-- The affine slice t ↦ Trace (exp (A + t • B)) has derivative
Trace (B * exp A) at zero. -/
theorem hasDerivAt_trace_exp_line_zero
    (A B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ Matrix.trace (exp (A + t • B))) (Matrix.trace (B * exp A)) 0 := by
  let g : ℕ → ℝ → ℝ := fun m t ↦
    Matrix.trace ((A + t • B) ^ (m + 1)) / ((Nat.factorial (m + 1)) : ℝ)
  let g' : ℕ → ℝ → ℝ := fun m t ↦
    Matrix.trace (B * (A + t • B) ^ m) / ((Nat.factorial m) : ℝ)
  have hg :
      ∀ m t, t ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g m) (g' m t) t := by
    intro m t ht
    simpa [g, g'] using
      hasDerivAt_trace_exp_term (ι := ι) (A := A) (B := B) m t
  rcases exists_trace_exp_majorant (ι := ι) A B with ⟨u, hu, hu_bound⟩
  have hg_bound :
      ∀ m t, t ∈ Set.Ioo (-1 : ℝ) 1 → ‖g' m t‖ ≤ u m := by
    intro m t ht
    simpa [g'] using hu_bound m t ht
  have hg0 :
      Summable (fun m : ℕ => g m 0) := by
    have hsum :
        Summable
          (fun m : ℕ ↦ Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • A ^ m)) := by
      simpa [traceCLM_apply] using
        (expSeries_summable' (𝕂 := ℝ) A).mapL (traceCLM (ι := ι))
    simpa [g, Function.comp_def, Nat.succ_eq_add_one, div_eq_mul_inv, Matrix.trace_smul,
      mul_assoc, mul_comm, mul_left_comm] using!
      hsum.comp_injective Nat.succ_injective
  have htsum :
      HasDerivAt (fun t : ℝ ↦ ∑' m : ℕ, g m t) (∑' m : ℕ, g' m 0) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg_bound ?_ hg0 ?_
    · norm_num
    · norm_num
  let leftMul : Matrix ι ι ℝ →L[ℝ] (Matrix ι ι ℝ) :=
    ⟨LinearMap.mulLeft ℝ B, (LinearMap.mulLeft ℝ B).continuous_of_finiteDimensional⟩
  have hleftSummable :
      Summable (fun m : ℕ ↦ (((Nat.factorial m : ℕ) : ℝ)⁻¹) • (B * A ^ m)) := by
    simpa [leftMul, Matrix.mul_smul] using
      (expSeries_summable' (𝕂 := ℝ) A).mapL leftMul
  have hexpA :
      exp A = ∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • A ^ m := by
    simpa using
      (congrArg (fun f : Matrix ι ι ℝ → (Matrix ι ι ℝ) ↦ f A) (exp_eq_tsum (𝕂 := ℝ) (𝔸 := (Matrix ι ι ℝ))))
  have hleftTsum :
      ∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • (B * A ^ m) = B * exp A := by
    calc
      ∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • (B * A ^ m)
        = ∑' m : ℕ, B * ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • A ^ m) := by
            apply tsum_congr
            intro m
            rw [Matrix.mul_smul]
      _ = B * ∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • A ^ m := by
            symm
            simpa [leftMul] using leftMul.map_tsum (expSeries_summable' (𝕂 := ℝ) A)
      _ = B * exp A := by rw [hexpA]
  have hderiv_sum :
      (∑' m : ℕ, g' m 0) = Matrix.trace (B * exp A) := by
    calc
      (∑' m : ℕ, g' m 0)
        = ∑' m : ℕ, Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • (B * A ^ m)) := by
            apply tsum_congr
            intro m
            simp [g', div_eq_mul_inv, Matrix.trace_smul, mul_comm]
      _ = Matrix.trace (∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • (B * A ^ m)) := by
            symm
            simpa [traceCLM_apply] using
              (traceCLM (ι := ι)).map_tsum hleftSummable
      _ = Matrix.trace (B * exp A) := by rw [hleftTsum]
  have hseries :
      HasDerivAt
        (fun t : ℝ ↦ Matrix.trace (1 : Matrix ι ι ℝ) + ∑' m : ℕ, g m t)
        (Matrix.trace (B * exp A))
        0 := by
    rw [← hderiv_sum]
    exact (htsum.const_add (Matrix.trace (1 : Matrix ι ι ℝ)))
  convert hseries using 1
  ext t
  simpa [g] using trace_exp_eq_trace_one_add_tsum (ι := ι) (A := A) (B := B) t

/-- The trace of the matrix exponential on finite real square matrices is twice continuously
differentiable for the Frobenius norm. -/
theorem contDiff_two_trace_exp :
    ContDiff ℝ 2 (fun A : Matrix ι ι ℝ ↦ Matrix.trace (exp A)) := by
  have hexp : AnalyticOnNhd ℝ (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) Set.univ :=
    fun A _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := Matrix ι ι ℝ) A
  change ContDiff ℝ 2 (fun A : Matrix ι ι ℝ ↦ traceCLM (exp A))
  exact (traceCLM (ι := ι)).contDiff.comp (hexp.contDiff : ContDiff ℝ 2 _)

end Matrix
