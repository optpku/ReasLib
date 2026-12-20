/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.MatrixInfra.CourantFischer
import ReasLib.Analysis.Matrix.FunctionalCalculus
import ReasLib.Analysis.Matrix.InversePerspective
import ReasLib.Analysis.Matrix.PositiveIntegral
import ReasLib.Analysis.Matrix.RelativeEntropy
import Mathlib.LinearAlgebra.Lagrange

/-!
# Loewner comparisons and Lieb concavity

The Courant–Fischer bounds give Loewner monotonicity of the sorted eigenvalues
and monotone spectral traces. The relative-entropy integral representation gives
Lieb concavity through the Gibbs variational argument.
-/

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open NormedSpace Module

noncomputable section

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rayleigh quotients are monotone for the Loewner order on self-adjoint real linear maps. -/
theorem rayleighQuotient_mono_of_le {A B : E →ₗ[ℝ] E} (hAB : A ≤ B) {x : E}
    (hx : x ≠ 0) :
    rayleighQuotient A x ≤ rayleighQuotient B x := by
  have hpos : (B - A).IsPositive := LinearMap.le_def.mp hAB
  have hinner : 0 ≤ inner ℝ ((B - A) x) x := hpos.inner_nonneg_left x
  have hden : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  unfold rayleighQuotient
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hadd : inner ℝ (B x) x = inner ℝ (A x) x + inner ℝ ((B - A) x) x := by
    rw [show B x = A x + (B - A) x by simp]
    rw [inner_add_left]
  rw [hadd]
  exact le_add_of_nonneg_right hinner

end LinearMap

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/--
The sorted eigenvalues of Hermitian matrices are monotone for the Loewner order.

The order `X ≤ Y` is Mathlib's scoped matrix Loewner order, i.e. `(Y - X).PosSemidef`. The
eigenvalues are the decreasingly ordered real eigenvalues obtained from the Euclidean linear map.
-/
theorem loewner_eigenvalue_monotonicity_hdp
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X ≤ Y)
    (i : Fin (Fintype.card n)) :
    hX.eigenvalues₀ i ≤ hY.eigenvalues₀ i := by
  let hXlin : X.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hX
  let hYlin : Y.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hY
  let L : Submodule ℝ (EuclideanSpace ℝ n) :=
    hXlin.leadingEigenSubspace finrank_euclideanSpace (Nat.succ_le_of_lt i.2)
  let R : Submodule ℝ (EuclideanSpace ℝ n) :=
    hYlin.trailingEigenSubspace finrank_euclideanSpace i
  have hLdim : finrank ℝ L = i.1 + 1 := by
    simpa [L] using hXlin.finrank_leadingEigenSubspace finrank_euclideanSpace
      (Nat.succ_le_of_lt i.2)
  have hRdim : finrank ℝ R = Fintype.card n - i.1 := by
    simpa [R] using hYlin.finrank_trailingEigenSubspace finrank_euclideanSpace i
  have hdimlt : finrank ℝ (EuclideanSpace ℝ n) < finrank ℝ L + finrank ℝ R := by
    rw [finrank_euclideanSpace, hLdim, hRdim]
    omega
  obtain ⟨x, hxL, hxR, hx0⟩ :=
    Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank L R hdimlt
  have hlin : X.toEuclideanLin ≤ Y.toEuclideanLin := by
    rw [LinearMap.le_def]
    have hpos : ((Y - X).toEuclideanLin).IsPositive := by
      exact Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hXY)
    convert hpos using 1
    ext v
    simp
  exact (hXlin.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
      finrank_euclideanSpace i hxL hx0).trans
    ((LinearMap.rayleighQuotient_mono_of_le hlin hx0).trans
      (hYlin.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
        finrank_euclideanSpace i hxR hx0))

/--
The spectral trace of a weakly increasing scalar function is monotone for the Loewner order.

The conclusion is stated through `spectralTrace`, i.e. `tr f(X) = Σᵢ f(λᵢ(X))`.
-/
theorem loewner_trace_functionalCalculus_monotonicity_hdp
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X ≤ Y)
    {f : ℝ → ℝ} (hf : Monotone f) :
    spectralTrace hX f ≤ spectralTrace hY f := by
  unfold spectralTrace
  exact Finset.sum_le_sum fun i _ =>
    hf (loewner_eigenvalue_monotonicity_hdp hX hY hXY i)

/-- Trace exponential is monotone under Loewner order on Hermitian matrices. -/
theorem trace_exp_monotone_of_le
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X ≤ Y) :
    trace (exp X) ≤ trace (exp Y) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (a := X) (ha := (show IsSelfAdjoint X from hX)),
    ← CFC.real_exp_eq_normedSpace_exp (a := Y) (ha := (show IsSelfAdjoint Y from hY))]
  rw [trace_cfc_eq_spectralTrace hX Real.exp, trace_cfc_eq_spectralTrace hY Real.exp]
  exact loewner_trace_functionalCalculus_monotonicity_hdp hX hY hXY Real.exp_monotone

/-- The Lieb trace function `X ↦ tr exp(H + log X)`. -/
def liebTraceFunction (H : Matrix n n ℝ) (X : Matrix n n ℝ) : ℝ :=
  trace (exp (H + CFC.log X))

/-- The Lieb trace function is continuous on positive-definite real symmetric matrices. -/
theorem continuousOn_liebTraceFunction (H : Matrix n n ℝ) :
    ContinuousOn (liebTraceFunction H) (positiveDefiniteSymmetricMatrices n) := by
  have hlog : ContinuousOn (fun X : Matrix n n ℝ => CFC.log X)
      (positiveDefiniteSymmetricMatrices n) :=
    continuousOn_cfc_log_positiveDefiniteSymmetricMatrices (n := n)
  unfold liebTraceFunction
  have hinside : ContinuousOn (fun X : Matrix n n ℝ => H + CFC.log X)
      (positiveDefiniteSymmetricMatrices n) := continuousOn_const.add hlog
  have hexp : Continuous (fun A : Matrix n n ℝ => exp A) :=
    continuous_iff_continuousAt.mpr fun A =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := Matrix n n ℝ) A).continuousAt
  have htrace : Continuous (fun A : Matrix n n ℝ => trace A) := by fun_prop
  exact htrace.comp_continuousOn (hexp.comp_continuousOn hinside)

/-- Pointwise form of continuity of the Lieb trace function on the positive-definite domain. -/
theorem continuousWithinAt_liebTraceFunction
    (H : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X ∈ positiveDefiniteSymmetricMatrices n) :
    ContinuousWithinAt (liebTraceFunction H) (positiveDefiniteSymmetricMatrices n) X :=
  (continuousOn_liebTraceFunction H).continuousWithinAt hX

/--
Klein's inequality implies a Gibbs variational upper bound for the Lieb trace function.

For every positive-definite `A`,
`tr(AH) + tr(A) - D(A || X) ≤ tr exp(H + log X)`.
-/
theorem liebTraceFunction_gibbs_upper_of_klein
    (hklein : ∀ ⦃A B : Matrix n n ℝ⦄, A.PosDef → B.PosDef →
      trace (A - B) ≤ traceMatrixRelativeEntropy A B)
    {H X A : Matrix n n ℝ} (hH : H.IsHermitian) (hA : A.PosDef) :
    trace (A * H) + trace A - traceMatrixRelativeEntropy A X ≤
      liebTraceFunction H X := by
  let B : Matrix n n ℝ := exp (H + CFC.log X)
  have hlogX : (CFC.log X).IsHermitian :=
    (show IsSelfAdjoint (CFC.log X) from IsSelfAdjoint.log).isHermitian
  have hB : B.PosDef := by
    exact exp_posDef_of_isHermitian (hH.add hlogX)
  have hklein_B : trace (A - B) ≤ traceMatrixRelativeEntropy A B :=
    hklein hA hB
  have hD :
      traceMatrixRelativeEntropy A B =
        traceMatrixRelativeEntropy A X - trace (A * H) := by
    simpa [B] using
      traceMatrixRelativeEntropy_exp_log_eq (H := H) (X := X) (A := A) hH
  have htrace_sub : trace (A - B) = trace A - trace B := trace_sub A B
  have htraceB : trace B = liebTraceFunction H X := rfl
  rw [hD, htrace_sub, htraceB] at hklein_B
  linarith

/--
For Hermitian `Z`, the Lieb trace function at `exp Z` equals `tr exp(H + Z)`.
-/
theorem liebTraceFunction_exp_eq (H : Matrix n n ℝ) {Z : Matrix n n ℝ}
    (hZ : Z.IsHermitian) :
    liebTraceFunction H (exp Z) = trace (exp (H + Z)) := by
  unfold liebTraceFunction
  rw [CFC.log_exp Z (ha := (show IsSelfAdjoint Z from hZ))]

/--
Lieb concavity for a fixed Hermitian real shift.

For a fixed real symmetric matrix `H`, the function
`X ↦ tr exp(H + log X)` is concave on the positive definite real symmetric matrices.
-/
def lieb_inequality_hdp (H : Matrix n n ℝ) : Prop :=
  H.IsHermitian →
    ConcaveOn ℝ (positiveDefiniteSymmetricMatrices n) (liebTraceFunction H)

/--
Relative-entropy joint convexity plus Klein's inequality imply deterministic Lieb concavity.

The Gibbs variational argument uses these two relative-entropy inequalities.
-/
theorem lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein
    (H : Matrix n n ℝ)
    (hjconv : ∀ ⦃A₁ A₂ B₁ B₂ : Matrix n n ℝ⦄,
      A₁.PosDef → A₂.PosDef → B₁.PosDef → B₂.PosDef →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        let A := a • A₁ + b • A₂
        let B := a • B₁ + b • B₂
        traceMatrixRelativeEntropy A B ≤
          a * traceMatrixRelativeEntropy A₁ B₁ +
            b * traceMatrixRelativeEntropy A₂ B₂)
    (hklein : ∀ ⦃A B : Matrix n n ℝ⦄, A.PosDef → B.PosDef →
      trace (A - B) ≤ traceMatrixRelativeEntropy A B) :
    lieb_inequality_hdp H := by
  intro hH
  refine ⟨positiveDefiniteSymmetricMatrices_convex, ?_⟩
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  let X : Matrix n n ℝ := a • X₁ + b • X₂
  let A₁ : Matrix n n ℝ := exp (H + CFC.log X₁)
  let A₂ : Matrix n n ℝ := exp (H + CFC.log X₂)
  let A : Matrix n n ℝ := a • A₁ + b • A₂
  have hlogX₁ : (CFC.log X₁).IsHermitian :=
    (show IsSelfAdjoint (CFC.log X₁) from IsSelfAdjoint.log).isHermitian
  have hlogX₂ : (CFC.log X₂).IsHermitian :=
    (show IsSelfAdjoint (CFC.log X₂) from IsSelfAdjoint.log).isHermitian
  have hA₁ : A₁.PosDef := by
    simpa [A₁] using exp_posDef_of_isHermitian (hH.add hlogX₁)
  have hA₂ : A₂.PosDef := by
    simpa [A₂] using exp_posDef_of_isHermitian (hH.add hlogX₂)
  have hA : A.PosDef := by
    exact positiveDefiniteSymmetricMatrices_convex hA₁ hA₂ ha hb hab
  have hX : X.PosDef := by
    exact positiveDefiniteSymmetricMatrices_convex hX₁ hX₂ ha hb hab
  have hupper :
      trace (A * H) + trace A - traceMatrixRelativeEntropy A X ≤
        liebTraceFunction H X :=
    liebTraceFunction_gibbs_upper_of_klein hklein hH hA
  have hconv :
      traceMatrixRelativeEntropy A X ≤
        a * traceMatrixRelativeEntropy A₁ X₁ +
          b * traceMatrixRelativeEntropy A₂ X₂ := by
    simpa [A, X] using
      (hjconv hA₁ hA₂ hX₁ hX₂ ha hb hab)
  have hD₁ : traceMatrixRelativeEntropy A₁ X₁ = trace (A₁ * H) := by
    simpa [A₁] using
      traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul (H := H) (X := X₁) hH
  have hD₂ : traceMatrixRelativeEntropy A₂ X₂ = trace (A₂ * H) := by
    simpa [A₂] using
      traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul (H := H) (X := X₂) hH
  have htraceH : trace (A * H) =
      a * trace (A₁ * H) + b * trace (A₂ * H) := by
    simp [A, add_mul, trace_add, trace_smul]
  have htraceA : trace A = a * trace A₁ + b * trace A₂ := by
    simp [A, trace_add, trace_smul]
  have hleft :
      a * liebTraceFunction H X₁ + b * liebTraceFunction H X₂ =
        a * trace A₁ + b * trace A₂ := by
    simp [liebTraceFunction, A₁, A₂]
  have hexpr :
      a * liebTraceFunction H X₁ + b * liebTraceFunction H X₂ ≤
        trace (A * H) + trace A - traceMatrixRelativeEntropy A X := by
    rw [hleft, htraceH, htraceA]
    nlinarith
  exact hexpr.trans hupper

/-- The left/right density integral yields Lieb concavity for every Hermitian real shift. -/
theorem lieb_inequality_hdp_of_leftRight_density_integral_representation
    (H : Matrix n n ℝ) :
    lieb_inequality_hdp H :=
  lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein H
    (fun {A₁ A₂ B₁ B₂} hA₁ hA₂ hB₁ hB₂ {a b} ha hb hab =>
      traceMatrixRelativeEntropy_jointConvex
        (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂)
        hA₁ hA₂ hB₁ hB₂ (a := a) (b := b) ha hb hab)
    (fun {A B} hA hB =>
      traceMatrixRelativeEntropy_klein (A := A) (B := B) hA hB)

/--
For a fixed real symmetric matrix `H`, the function
`X ↦ tr exp(H + log X)` is concave on the positive-definite real symmetric matrices.
-/
theorem lieb_inequality_hdp_5_4_8
    (H : Matrix n n ℝ) (hH : H.IsHermitian) :
    ConcaveOn ℝ (positiveDefiniteSymmetricMatrices n) (liebTraceFunction H) :=
  (lieb_inequality_hdp_of_leftRight_density_integral_representation H) hH

end Matrix
