/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.PosSemidef.Trace
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The matrix inverse perspective

A Schur-complement certificate gives joint convexity of the rectangular inverse perspective
and its scalar trace pairing with a positive semidefinite matrix.
-/

public section

open scoped MatrixOrder

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section InversePerspective

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- The Schur-complement block matrix witnessing the inverse perspective is PSD. -/
theorem inversePerspectiveBlock_posSemidef
    (B : Matrix m k ℝ) {D : Matrix k k ℝ} (hD : D.PosDef) :
    (fromBlocks (B * D⁻¹ * Bᴴ) B Bᴴ D).PosSemidef := by
  cases hD.isUnit.nonempty_invertible
  rw [Matrix.PosDef.fromBlocks₂₂ (A := B * D⁻¹ * Bᴴ) B hD]
  simpa using Matrix.PosSemidef.zero

/--
Joint convexity of the matrix inverse perspective `(B, D) ↦ B D⁻¹ Bᴴ`.

This is the Schur-complement form of the standard perspective theorem for the operator-convex
inverse, and is one of the finite-dimensional inputs for matrix relative entropy.
-/
theorem inversePerspective_jointConvex
    {B₁ B₂ : Matrix m k ℝ} {D₁ D₂ : Matrix k k ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let B := a • B₁ + b • B₂
    let D := a • D₁ + b • D₂
    B * D⁻¹ * Bᴴ ≤
      a • (B₁ * D₁⁻¹ * B₁ᴴ) + b • (B₂ * D₂⁻¹ * B₂ᴴ) := by
  intro B D
  let A₁ := B₁ * D₁⁻¹ * B₁ᴴ
  let A₂ := B₂ * D₂⁻¹ * B₂ᴴ
  let A := a • A₁ + b • A₂
  have hD : D.PosDef := by
    exact positiveDefiniteSymmetricMatrices_convex hD₁ hD₂ ha hb hab
  have hblock₁ : (fromBlocks A₁ B₁ B₁ᴴ D₁).PosSemidef :=
    inversePerspectiveBlock_posSemidef B₁ hD₁
  have hblock₂ : (fromBlocks A₂ B₂ B₂ᴴ D₂).PosSemidef :=
    inversePerspectiveBlock_posSemidef B₂ hD₂
  have hblock_combo :
      (a • fromBlocks A₁ B₁ B₁ᴴ D₁ +
        b • fromBlocks A₂ B₂ B₂ᴴ D₂).PosSemidef :=
    (hblock₁.smul ha).add (hblock₂.smul hb)
  have hblock : (fromBlocks A B Bᴴ D).PosSemidef := by
    convert hblock_combo using 1
    simp [A, B, D, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
  cases hD.isUnit.nonempty_invertible
  have hschur : (A - B * D⁻¹ * Bᴴ).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ (A := A) B hD).mp hblock
  rw [Matrix.le_iff]
  simpa [A, A₁, A₂] using hschur

end InversePerspective

/-- The linear trace functional `X ↦ tr(XY)`, for fixed right factor `Y`. -/
@[expose] def traceRightMulLinearMap (Y : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun X := trace (X * Y)
  map_add' X Z := by simp [add_mul, trace_add]
  map_smul' a X := by simp [trace_smul]

/-- Evaluating the trace pairing at `X` gives the trace of `XY`. -/
@[simp]
theorem traceRightMulLinearMap_apply (Y X : Matrix n n ℝ) :
    traceRightMulLinearMap Y X = trace (X * Y) := rfl

/-- For positive-semidefinite `X`, the functional `Y ↦ tr(XY)` is Loewner-monotone in `Y`. -/
theorem traceRightMulLinearMap_mono_of_posSemidef {X Y Z : Matrix n n ℝ}
    (hX : X.PosSemidef) (hYZ : Y ≤ Z) :
    traceRightMulLinearMap Y X ≤ traceRightMulLinearMap Z X := by
  rw [traceRightMulLinearMap_apply, traceRightMulLinearMap_apply]
  have hdiff : (Z - Y).PosSemidef := Matrix.le_iff.mp hYZ
  have hnonneg : 0 ≤ trace (X * (Z - Y)) :=
    hX.trace_mul_nonneg hdiff
  have htrace_sub : trace (X * (Z - Y)) = trace (X * Z) - trace (X * Y) := by
    simp [mul_sub, trace_sub]
  linarith

section TraceInversePerspective

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- Trace-paired scalar form of joint convexity of the matrix inverse perspective. -/
theorem trace_inversePerspective_jointConvex
    {X : Matrix m m ℝ} (hX : X.PosSemidef)
    {B₁ B₂ : Matrix m k ℝ} {D₁ D₂ : Matrix k k ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let B := a • B₁ + b • B₂
    let D := a • D₁ + b • D₂
    trace (X * (B * D⁻¹ * Bᴴ)) ≤
      a * trace (X * (B₁ * D₁⁻¹ * B₁ᴴ)) +
        b * trace (X * (B₂ * D₂⁻¹ * B₂ᴴ)) := by
  intro B D
  have hpersp :=
    inversePerspective_jointConvex (m := m) (k := k)
      (B₁ := B₁) (B₂ := B₂) (D₁ := D₁) (D₂ := D₂) hD₁ hD₂ ha hb hab
  change B * D⁻¹ * Bᴴ ≤
      a • (B₁ * D₁⁻¹ * B₁ᴴ) + b • (B₂ * D₂⁻¹ * B₂ᴴ) at hpersp
  have htrace :=
    traceRightMulLinearMap_mono_of_posSemidef (X := X) hX hpersp
  simpa [traceRightMulLinearMap_apply, mul_add, mul_smul, trace_add, trace_smul] using htrace

end TraceInversePerspective

end Matrix
