/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Positive matrix integrals

Continuous linear entry and quadratic-form evaluation show that Bochner integration preserves
almost-everywhere positive semidefiniteness. It also preserves positive definiteness under a
nonzero measure.
-/

public section

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section IntegralPosSemidef

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evaluation at a fixed row and column is continuous and linear for the product topology. -/
@[expose] def matrixEntryContinuousLinearMap {m n : Type*} (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => n → ℝ) i)

omit [Fintype n] [DecidableEq n] in
/-- The continuous entry map evaluates to the specified matrix entry. -/
@[simp] theorem matrixEntryContinuousLinearMap_apply {m n : Type*} (i : m) (j : n)
    (M : Matrix m n ℝ) :
    matrixEntryContinuousLinearMap i j M = M i j := rfl

/-- The continuous-linear trace functional `X ↦ tr(XY)`, for fixed right factor `Y`. -/
@[expose] def traceRightMulContinuousLinearMap (Y : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  ∑ i, ∑ j, (Y j i) • matrixEntryContinuousLinearMap i j

omit [DecidableEq n] in
/-- The continuous trace pairing evaluates to the trace of the matrix product. -/
theorem traceRightMulContinuousLinearMap_apply
    (Y X : Matrix n n ℝ) :
    traceRightMulContinuousLinearMap Y X = trace (X * Y) := by
  simp [traceRightMulContinuousLinearMap, Matrix.trace, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => mul_comm (Y y x) (X x y)

/-- The quadratic form evaluated at a fixed vector is continuous and linear in the matrix. -/
@[expose] def matrixQuadraticFormContinuousLinearMap (x : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  ∑ i, ∑ j, (x i * x j) • matrixEntryContinuousLinearMap i j

omit [DecidableEq n] in
/-- The continuous quadratic-form map evaluates to the dot product of the vector with its
matrix image. -/
theorem matrixQuadraticFormContinuousLinearMap_apply
    (x : n → ℝ) (M : Matrix n n ℝ) :
    matrixQuadraticFormContinuousLinearMap x M =
      dotProduct (star x) (Matrix.mulVec M x) := by
  simp [matrixQuadraticFormContinuousLinearMap, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change x i * x j * M i j = x i * (M i j * x j)
  ring

/-- Bochner integration preserves positive semidefiniteness of real matrices. -/
theorem integral_posSemidef_of_ae
    {μ : Measure Ω} {M : Ω → Matrix n n ℝ}
    (hM_int : Integrable M μ) (hM_psd : ∀ᵐ ω ∂μ, (M ω).PosSemidef) :
    (∫ ω, M ω ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?hHerm ?hquad
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have hentry : ∀ᵐ ω ∂μ,
        matrixEntryContinuousLinearMap j i (M ω) =
          matrixEntryContinuousLinearMap i j (M ω) := by
      filter_upwards [hM_psd] with ω hω
      exact hω.1.apply i j
    calc
      star ((∫ ω, M ω ∂μ) j i) =
          matrixEntryContinuousLinearMap j i (∫ ω, M ω ∂μ) := by simp
      _ = ∫ ω, matrixEntryContinuousLinearMap j i (M ω) ∂μ := by
        exact (ContinuousLinearMap.integral_comp_comm
          (matrixEntryContinuousLinearMap j i) hM_int).symm
      _ = ∫ ω, matrixEntryContinuousLinearMap i j (M ω) ∂μ := by
        exact integral_congr_ae hentry
      _ = matrixEntryContinuousLinearMap i j (∫ ω, M ω ∂μ) := by
        exact ContinuousLinearMap.integral_comp_comm
          (matrixEntryContinuousLinearMap i j) hM_int
      _ = (∫ ω, M ω ∂μ) i j := by simp
  · intro x
    have hq_int :
        Integrable
          (fun ω => dotProduct (star x) (Matrix.mulVec (M ω) x)) μ := by
      simpa [matrixQuadraticFormContinuousLinearMap_apply] using
        (matrixQuadraticFormContinuousLinearMap x).integrable_comp hM_int
    have hq_nonneg :
        0 ≤ᵐ[μ] fun ω => dotProduct (star x) (Matrix.mulVec (M ω) x) := by
      filter_upwards [hM_psd] with ω hω
      exact hω.dotProduct_mulVec_nonneg x
    calc
      0 ≤ ∫ ω, dotProduct (star x) (Matrix.mulVec (M ω) x) ∂μ :=
        integral_nonneg_of_ae hq_nonneg
      _ = matrixQuadraticFormContinuousLinearMap x (∫ ω, M ω ∂μ) := by
        calc
          ∫ ω, dotProduct (star x) (Matrix.mulVec (M ω) x) ∂μ =
              ∫ ω, matrixQuadraticFormContinuousLinearMap x (M ω) ∂μ := by
            exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
              (matrixQuadraticFormContinuousLinearMap_apply x (M ω)).symm)
          _ = matrixQuadraticFormContinuousLinearMap x (∫ ω, M ω ∂μ) := by
            exact ContinuousLinearMap.integral_comp_comm
              (matrixQuadraticFormContinuousLinearMap x) hM_int
      _ = dotProduct (star x) (Matrix.mulVec (∫ ω, M ω ∂μ) x) := by
        rw [matrixQuadraticFormContinuousLinearMap_apply]

/-- Under a nonzero measure, the Bochner integral of an integrable, almost-everywhere
positive-definite real matrix function is positive definite. -/
theorem integral_posDef_of_ae
    {μ : Measure Ω} [NeZero μ] {M : Ω → Matrix n n ℝ}
    (hM_int : Integrable M μ) (hM_pd : ∀ᵐ ω ∂μ, (M ω).PosDef) :
    (∫ ω, M ω ∂μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (integral_posSemidef_of_ae hM_int (hM_pd.mono fun _ hω => hω.posSemidef)).1 ?_
  intro x hx
  let q : Ω → ℝ := fun ω => matrixQuadraticFormContinuousLinearMap x (M ω)
  have hq_int : Integrable q μ :=
    (matrixQuadraticFormContinuousLinearMap x).integrable_comp hM_int
  have hq_pos : ∀ᵐ ω ∂μ, 0 < q ω := by
    filter_upwards [hM_pd] with ω hω
    simpa only [q, matrixQuadraticFormContinuousLinearMap_apply] using
      hω.dotProduct_mulVec_pos hx
  have hsupport_ae : Set.univ ≤ᵐ[μ] Function.support q := by
    filter_upwards [hq_pos] with ω hω _
    exact ne_of_gt hω
  have hsupport_pos : 0 < μ (Function.support q) :=
    (Measure.measure_univ_pos.mpr (NeZero.ne μ)).trans_le (measure_mono_ae hsupport_ae)
  have hq_integral_pos : 0 < ∫ ω, q ω ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (hq_pos.mono fun _ hω => hω.le) hq_int).2
      hsupport_pos
  calc
    0 < ∫ ω, q ω ∂μ := hq_integral_pos
    _ = matrixQuadraticFormContinuousLinearMap x (∫ ω, M ω ∂μ) :=
      ContinuousLinearMap.integral_comp_comm (matrixQuadraticFormContinuousLinearMap x) hM_int
    _ = dotProduct (star x) (Matrix.mulVec (∫ ω, M ω ∂μ) x) :=
      matrixQuadraticFormContinuousLinearMap_apply x _

/-- Bochner integration is monotone for integrable real matrix functions ordered
almost everywhere in the Loewner order. -/
theorem integral_mono_ae {μ : Measure Ω}
    {A B : Ω → Matrix n n ℝ}
    (hA_int : Integrable A μ) (hB_int : Integrable B μ)
    (hle : ∀ᵐ ω ∂μ, A ω ≤ B ω) :
    (∫ ω, A ω ∂μ) ≤ ∫ ω, B ω ∂μ := by
  rw [Matrix.le_iff]
  have hdiff_int : Integrable (fun ω => B ω - A ω) μ := hB_int.sub hA_int
  have hdiff_psd : ∀ᵐ ω ∂μ, (B ω - A ω).PosSemidef :=
    hle.mono fun _ hω => Matrix.le_iff.mp hω
  have hpsd := Matrix.integral_posSemidef_of_ae hdiff_int hdiff_psd
  rwa [integral_sub hB_int hA_int] at hpsd

end IntegralPosSemidef

end Matrix
