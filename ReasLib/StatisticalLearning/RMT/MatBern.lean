/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.RMT.Lieb
import ReasLib.MeasureTheory.Measure.Measurability
import ReasLib.MeasureTheory.Matrix
import ReasLib.Analysis.SpecialFunctions.Exponential
import ReasLib.Analysis.Matrix.PositiveIntegral
import ReasLib.Analysis.Matrix.FunctionalCalculus
import Mathlib.Probability.Independence.Basic

/-!
# Matrix Bernstein Inequality

The matrix Bernstein inequality bounds the operator-norm tail of a finite sum of independent,
centered real symmetric random matrices. The proof uses a Lieb recursion on the product law
and compares the trace moment-generating function with the matrix variance.

## Main definitions

* `RMT.matrixBernsteinSum`: the random sum `∑ᵢ Xᵢ`.
* `RMT.matrixBernsteinTraceMgf`: the trace MGF `E tr exp(λ∑ᵢ Xᵢ)`.
* `RMT.matrixBernsteinIndividualMgf`: the individual matrix MGF `E exp(λXᵢ)`.
* `RMT.matrixBernsteinLogMgfSum`: the log-MGF sum `∑ᵢ log E exp(λXᵢ)`.
* `RMT.matrixBernsteinPiFamily`: the canonical coordinate family on a finite product matrix
  space.
* `RMT.matrixBernsteinVarianceMatrix`: the matrix variance proxy `∑ᵢ E Xᵢ²`.
* `RMT.matrixBernsteinVarianceProxy`: the scalar variance proxy `‖∑ᵢ E Xᵢ²‖`.
* `RMT.matrixLargestEigenvalue`: the largest sorted eigenvalue of a Hermitian matrix.
* `RMT.matrixBernsteinUpperTailEvent` / `RMT.matrixBernsteinLowerTailEvent`: the one-sided
  spectral tail events of the sum and its negative.
* `RMT.matrixBernsteinMgfRate`: the scalar rate `g(λ)`.
* `RMT.matrixBernsteinOptimizingLambda`: the optimizing value of `λ` for the one-sided tail bound.
* `RMT.matrixBernsteinOneSidedTailBound`: the one-sided Bernstein right-hand side.
* `RMT.matrixBernsteinTailBound`: the two-sided Bernstein bound.
* `RMT.matrix_bernstein_inequality_hdp`: the two-sided matrix Bernstein proposition.

## Main results

* `RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound`: the fixed-`λ` Markov step for the upper
  spectral tail.
* `RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda`: the optimized
  fixed-`λ` Markov bound at the Bernstein tilt.
* `RMT.MatrixBernstein.upperTail_le_of_trace_mgf`: the optimized upper-tail bound for
  almost-everywhere Hermitian summands with an integrable trace exponential and a trace-MGF bound.
* `RMT.MatrixBernstein.norm_tail_le_of_trace_mgf`: the positive-variance norm-tail bound
  from trace integrability and optimized trace-MGF estimates for both signs.
* `RMT.matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound`: converts the variance-matrix
  trace bound into the scalar `n exp(g(λ)σ²)` trace-MGF bound.
* `RMT.matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds`: converts the
  Lieb-recursion trace bound and individual matrix MGF Loewner bounds into the variance trace
  bound.
* `RMT.matrixBernstein_lieb_recursion_of_independent`: the trace-MGF bound obtained by Lieb recursion
  for independent summands.
* `RMT.MatrixBernstein.norm_tail_le_of_lieb_and_individual_mgf`: the positive-variance norm-tail
  bound from the Lieb recursions and individual matrix MGF Loewner bounds for both signs.
* `RMT.MatrixBernstein.norm_tail_le_of_variance_trace`: the positive-variance norm-tail bound
  from trace integrability and variance-matrix trace bounds for both signs.
* `RMT.matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae`: the two-sided
  union bound under almost-sure inclusion in the spectral tails.
* `RMT.matrix_bernstein_inequality_hdp_of_no_summands`: the matrix Bernstein inequality for an empty family.
* `RMT.matrix_bernstein_inequality_hdp_all`: the matrix Bernstein inequality for every finite family.

## References

* `High-Dimensional Probability`, Theorem 5.4.1, Lemmas 5.4.9 and 5.4.10, and equations (5.15)
  and (5.17).
-/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section

namespace RMT

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Random matrix sums and moment-generating functions -/

/-- The family of real random matrices `Xᵢ` is independent under `μ`. -/
def MatrixBernsteinIndependent {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure Ω) : Prop :=
  iIndepFun X μ

/-- Negating each matrix in an independent family preserves independence under `μ`. -/
lemma MatrixBernsteinIndependent.neg {n N : ℕ}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure Ω}
    (hX : MatrixBernsteinIndependent X μ) :
    MatrixBernsteinIndependent (fun i ω => -X i ω) μ := by
  unfold MatrixBernsteinIndependent at hX ⊢
  simpa [Function.comp_def] using
    hX.comp (fun _ A => -A) (fun _ => continuous_neg.borel_measurable)

/-- The pointwise finite random matrix sum `∑ᵢ Xᵢ`. -/
def matrixBernsteinSum {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin N, X i ω

/--
The canonical coordinate family on a finite product of matrix spaces.

This is the product-law model of an independent finite family.
-/
def matrixBernsteinPiFamily {n N : ℕ} :
    Fin N →
      (Fin N → Matrix (Fin n) (Fin n) ℝ) →
        Matrix (Fin n) (Fin n) ℝ :=
  Function.eval

/-- The coordinate family evaluates a product point at the given coordinate. -/
@[simp]
lemma matrixBernsteinPiFamily_apply {n N : ℕ}
    (i : Fin N) (p : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    matrixBernsteinPiFamily i p = p i := rfl

/-- The trace moment-generating function `E tr exp(λ∑ᵢ Xᵢ)` under `μ`. -/
def matrixBernsteinTraceMgf {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ) : ℝ :=
  ∫ ω, Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) ∂μ

/-- The individual matrix moment-generating function `E exp(λXᵢ)` under `μ`. -/
def matrixBernsteinIndividualMgf {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (i : Fin N) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∫ ω, NormedSpace.exp (l • X i ω) ∂μ

/-- The individual matrix MGF of a product coordinate equals the exponential integral
under that coordinate’s marginal probability measure. -/
lemma matrixBernsteinIndividualMgf_piFamily {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] (l : ℝ) (i : Fin N) :
    matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
      ∫ A : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp (l • A) ∂μs i := by
  let Mat : Type := Matrix (Fin n) (Fin n) ℝ
  let f : Mat → Mat := fun A => NormedSpace.exp (l • A)
  have hmp : MeasurePreserving (fun p : Fin N → Mat => p i) (Measure.pi μs) (μs i) :=
    measurePreserving_eval (μ := μs) i
  have hf_meas :
      AEStronglyMeasurable f (Measure.map (fun p : Fin N → Mat => p i) (Measure.pi μs)) := by
    have hExp : Continuous (NormedSpace.exp : Mat → _) :=
      continuous_iff_continuousAt.mpr fun A =>
        (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
    exact (hExp.comp (continuous_const_smul l)).aestronglyMeasurable
  calc
    matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
        ∫ p : Fin N → Mat, f (p i) ∂Measure.pi μs := by
          rfl
    _ = ∫ A : Mat, f A ∂Measure.map (fun p : Fin N → Mat => p i) (Measure.pi μs) := by
          exact (integral_map (measurable_pi_apply i).aemeasurable hf_meas).symm
    _ = ∫ A : Mat, f A ∂μs i := by
          rw [hmp.map_eq]

/-- The logarithmic matrix-MGF sum `∑ᵢ log(E exp(λXᵢ))` under `μ`. -/
def matrixBernsteinLogMgfSum {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin N, CFC.log (matrixBernsteinIndividualMgf μ X l i)

/-- The log-MGF sum for the product probability measure is the sum of the CFC logarithms
of the individual exponential integrals under the marginal measures. -/
lemma matrixBernsteinLogMgfSum_piFamily {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] (l : ℝ) :
    matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l =
      ∑ i : Fin N,
        CFC.log (∫ A : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp (l • A) ∂μs i) := by
  simp [matrixBernsteinLogMgfSum, matrixBernsteinIndividualMgf_piFamily]

/-- The largest sorted eigenvalue of a real Hermitian matrix of positive dimension.
The function returns zero on non-Hermitian matrices. -/
def matrixLargestEigenvalue {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hA : A.IsHermitian then
    hA.eigenvalues₀ ⟨0, by simpa using hn⟩
  else 0

/-- The inclusive upper spectral tail event `λmax(∑ᵢ Xᵢ) ≥ t`. -/
def matrixBernsteinUpperTailEvent {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Set Ω :=
  {ω | matrixLargestEigenvalue hn (matrixBernsteinSum X ω) ≥ t}

/-- The inclusive lower spectral tail event `λmax(-∑ᵢ Xᵢ) ≥ t`. -/
def matrixBernsteinLowerTailEvent {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Set Ω :=
  {ω | matrixLargestEigenvalue hn (-(matrixBernsteinSum X ω)) ≥ t}

omit [MeasurableSpace Ω] in
/-- The lower spectral tail event is the upper spectral tail event of the negated summands. -/
@[simp]
lemma matrixBernsteinLowerTailEvent_eq_upperTailEvent_neg {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    matrixBernsteinLowerTailEvent hn X t =
      matrixBernsteinUpperTailEvent hn (fun i ω => -X i ω) t := by
  ext ω
  simp [matrixBernsteinLowerTailEvent, matrixBernsteinUpperTailEvent, matrixBernsteinSum]

/-- The matrix variance proxy `∑ᵢ E Xᵢ²` under `μ`. -/
def matrixBernsteinVarianceMatrix {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin N, ∫ ω, (X i ω) ^ 2 ∂μ

/-- The scalar variance proxy `σ² = ‖∑ᵢ E Xᵢ²‖` under `μ`. -/
def matrixBernsteinVarianceProxy {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖matrixBernsteinVarianceMatrix μ X‖

/-- An almost-everywhere Hermitian summand has positive-semidefinite square almost everywhere. -/
lemma matrixBernsteinVarianceSummand_sq_posSemidef_ae {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (i : Fin N)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    ∀ᵐ ω ∂μ, ((X i ω) ^ 2).PosSemidef := by
  filter_upwards [hX_symmetric] with ω hω
  have hsymm : (X i ω).IsSymm := by
    simpa using hω
  simpa [pow_two, hsymm.eq] using Matrix.posSemidef_self_mul_conjTranspose (X i ω)

/-- The integral of the square of an almost-everywhere Hermitian summand is Hermitian
when the square is integrable under `μ`. -/
lemma matrixBernsteinVarianceSummand_integral_isHermitian {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (i : Fin N)
    (h_square_integrable : Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    (∫ ω, (X i ω) ^ 2 ∂μ).IsHermitian :=
  (Matrix.integral_posSemidef_of_ae h_square_integrable
    (matrixBernsteinVarianceSummand_sq_posSemidef_ae i hX_symmetric)).1

/-- The sum of expected squares is Hermitian when each square is integrable and
each summand is Hermitian almost everywhere under `μ`. -/
lemma matrixBernsteinVarianceMatrix_isHermitian_ae {n N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    (matrixBernsteinVarianceMatrix μ X).IsHermitian := by
  classical
  let f : Fin N → Matrix (Fin n) (Fin n) ℝ := fun i => ∫ ω, (X i ω) ^ 2 ∂μ
  have hf : ∀ i, (f i).IsHermitian := fun i =>
    matrixBernsteinVarianceSummand_integral_isHermitian i
      (h_square_integrable i) (hX_symmetric i)
  have hsum : ∀ s : Finset (Fin N), (Finset.sum s f).IsHermitian := by
    intro s
    refine Finset.induction_on s ?base ?step
    · simp [f]
    · intro i s his hs
      rw [Finset.sum_insert his]
      exact (hf i).add hs
  simpa [matrixBernsteinVarianceMatrix, f] using hsum Finset.univ

omit [MeasurableSpace Ω] in
/-- The sum of the negated summands is the negative of the original sum. -/
@[simp]
lemma matrixBernsteinSum_neg {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) :
    matrixBernsteinSum (fun i ω => -X i ω) ω = -matrixBernsteinSum X ω := by
  simp [matrixBernsteinSum]

/-- Negating every summand leaves the sum of their expected squares unchanged. -/
@[simp]
lemma matrixBernsteinVarianceMatrix_neg {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    matrixBernsteinVarianceMatrix μ (fun i ω => -X i ω) =
      matrixBernsteinVarianceMatrix μ X := by
  simp [matrixBernsteinVarianceMatrix]

/-- Negating every summand leaves the operator norm of the sum of expected squares unchanged. -/
@[simp]
lemma matrixBernsteinVarianceProxy_neg {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    matrixBernsteinVarianceProxy μ (fun i ω => -X i ω) =
      matrixBernsteinVarianceProxy μ X := by
  simp [matrixBernsteinVarianceProxy, matrixBernsteinVarianceMatrix]

/-- The two-sided Bernstein bound `2n exp(-(t²/2)/(σ² + Kt/3))`. -/
def matrixBernsteinTailBound (n : ℕ) (σ_sq K t : ℝ) : ℝ :=
  2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + K * t / 3))

/-- The one-sided Bernstein bound `n exp(-(t²/2)/(σ² + Kt/3))`. -/
def matrixBernsteinOneSidedTailBound (n : ℕ) (σ_sq K t : ℝ) : ℝ :=
  (n : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + K * t / 3))

/-- The scalar Bernstein rate `g(λ) = (λ²/2)/(1 - |λ|K/3)`. -/
def matrixBernsteinMgfRate (K l : ℝ) : ℝ :=
  (l ^ 2 / 2) / (1 - |l| * K / 3)

/-- The Bernstein tilt `t / (σ² + Kt/3)`. -/
def matrixBernsteinOptimizingLambda (σ_sq K t : ℝ) : ℝ :=
  t / (σ_sq + K * t / 3)

/-- The matrix variance proxy is nonnegative since it is an operator norm. -/
lemma matrixBernsteinVarianceProxy_nonneg {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixBernsteinVarianceProxy μ X :=
  norm_nonneg _

/-- The scalar Bernstein MGF rate is nonnegative whenever its denominator is nonnegative. -/
lemma matrixBernsteinMgfRate_nonneg {K l : ℝ}
    (hden : 0 ≤ 1 - |l| * K / 3) :
    0 ≤ matrixBernsteinMgfRate K l := by
  exact div_nonneg (div_nonneg (sq_nonneg l) (by norm_num)) hden

omit [MeasurableSpace Ω] in
/-- For `|x| ≤ K` and `1 - |λ|K/3 > 0`, the scalar exponential `exp(λx)`
is bounded by `1 + λx + g(λ)x²`, using the uniform Bernstein denominator. -/
lemma matrixBernstein_scalar_mgfRate_envelope {K l x : ℝ}
    (hden : 0 < 1 - |l| * K / 3) (hx : |x| ≤ K) :
    Real.exp (l * x) ≤ 1 + l * x + matrixBernsteinMgfRate K l * x ^ 2 := by
  have h_abs_lx_le : |l * x| ≤ |l| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg l)
  have h_lK_lt : |l| * K < 3 := by nlinarith
  have hlocal_lt : |l * x| < 3 := h_abs_lx_le.trans_lt h_lK_lt
  have hbase := Real.exp_le_bernstein_quadratic_of_abs_lt_three hlocal_lt
  have hlocal_den_pos : 0 < 1 - |l * x| / 3 := by nlinarith
  have hden_le : 1 - |l| * K / 3 ≤ 1 - |l * x| / 3 := by nlinarith
  have hnum_nonneg : 0 ≤ (l * x) ^ 2 / 2 :=
    div_nonneg (sq_nonneg _) (by norm_num)
  have hquad_le :
      ((l * x) ^ 2 / 2) / (1 - |l * x| / 3) ≤
        ((l * x) ^ 2 / 2) / (1 - |l| * K / 3) :=
    div_le_div_of_nonneg_left hnum_nonneg hden hden_le
  have hquad_eq :
      ((l * x) ^ 2 / 2) / (1 - |l| * K / 3) =
        matrixBernsteinMgfRate K l * x ^ 2 := by
    simp [matrixBernsteinMgfRate]
    ring
  nlinarith

/-- For nonnegative variance, norm bound and threshold, the optimizing tilt denominator
`σ² + Kt/3` is nonnegative. -/
lemma matrixBernsteinOptimizingLambda_den_nonneg {σ_sq K t : ℝ}
    (hσ : 0 ≤ σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 ≤ σ_sq + K * t / 3 := by
  exact add_nonneg hσ (div_nonneg (mul_nonneg hK ht) (by norm_num))

/-- The optimizing tilt is nonnegative for nonnegative variance, norm bound and threshold. -/
lemma matrixBernsteinOptimizingLambda_nonneg {σ_sq K t : ℝ}
    (hσ : 0 ≤ σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 ≤ matrixBernsteinOptimizingLambda σ_sq K t := by
  exact div_nonneg ht (matrixBernsteinOptimizingLambda_den_nonneg hσ hK ht)

omit [MeasurableSpace Ω] in
/-- For positive variance and nonnegative norm bound and threshold, the denominator
of the MGF rate at the Bernstein tilt is `σ² / (σ² + Kt/3)`. -/
lemma matrixBernsteinMgfRate_den_optimizingLambda_eq
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 =
      σ_sq / (σ_sq + K * t / 3) := by
  have hd_pos : 0 < σ_sq + K * t / 3 := by
    exact add_pos_of_pos_of_nonneg hσ (div_nonneg (mul_nonneg hK ht) (by norm_num))
  have hl_nonneg : 0 ≤ matrixBernsteinOptimizingLambda σ_sq K t :=
    matrixBernsteinOptimizingLambda_nonneg hσ.le hK ht
  rw [abs_of_nonneg hl_nonneg]
  simp [matrixBernsteinOptimizingLambda]
  field_simp [hd_pos.ne']
  ring

omit [MeasurableSpace Ω] in
/-- Positive variance and nonnegative norm bound and threshold place the Bernstein tilt
strictly inside the domain where the MGF rate denominator is positive. -/
lemma matrixBernsteinMgfRate_den_optimizingLambda_pos
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 < 1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 := by
  rw [matrixBernsteinMgfRate_den_optimizingLambda_eq hσ hK ht]
  have hd_pos : 0 < σ_sq + K * t / 3 := by
    exact add_pos_of_pos_of_nonneg hσ (div_nonneg (mul_nonneg hK ht) (by norm_num))
  exact div_pos hσ hd_pos

omit [MeasurableSpace Ω] in
/-- At the Bernstein tilt, the Chernoff exponent equals `-(t²/2)/(σ² + Kt/3)`
for positive variance and nonnegative norm bound and threshold. -/
lemma matrixBernstein_chernoffExponent_optimizingLambda
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    -(matrixBernsteinOptimizingLambda σ_sq K t * t) +
        matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) * σ_sq =
      -(t ^ 2 / 2) / (σ_sq + K * t / 3) := by
  let d : ℝ := σ_sq + K * t / 3
  have hd_pos : 0 < d := by
    exact add_pos_of_pos_of_nonneg hσ (div_nonneg (mul_nonneg hK ht) (by norm_num))
  have hl_nonneg : 0 ≤ matrixBernsteinOptimizingLambda σ_sq K t :=
    matrixBernsteinOptimizingLambda_nonneg hσ.le hK ht
  have hden_eq := matrixBernsteinMgfRate_den_optimizingLambda_eq
    (σ_sq := σ_sq) (K := K) (t := t) hσ hK ht
  have hden_ne : 1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero hσ.ne' hd_pos.ne'
  simp [matrixBernsteinMgfRate, matrixBernsteinOptimizingLambda]
  rw [abs_of_nonneg]
  rotate_left
  · exact div_nonneg ht hd_pos.le
  field_simp [hd_pos.ne', hden_ne]
  ring

omit [MeasurableSpace Ω] in
/--
The optimized trace-MGF Markov right-hand side is exactly the one-sided Bernstein right-hand side.
-/
lemma matrixBernstein_optimizedTraceMgfBound_eq_oneSided
    (n : ℕ) {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    Real.exp (-(matrixBernsteinOptimizingLambda σ_sq K t * t)) *
        ((n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
              σ_sq)) =
      matrixBernsteinOneSidedTailBound n σ_sq K t := by
  have hexp :=
    matrixBernstein_chernoffExponent_optimizingLambda
      (σ_sq := σ_sq) (K := K) (t := t) hσ hK ht
  calc
    Real.exp (-(matrixBernsteinOptimizingLambda σ_sq K t * t)) *
        ((n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
              σ_sq))
        = (n : ℝ) *
            (Real.exp (-(matrixBernsteinOptimizingLambda σ_sq K t * t)) *
              Real.exp
                (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
                  σ_sq)) := by
          ring
    _ = (n : ℝ) *
          Real.exp
            (-(matrixBernsteinOptimizingLambda σ_sq K t * t) +
              matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
                σ_sq) := by
          rw [Real.exp_add]
    _ = matrixBernsteinOneSidedTailBound n σ_sq K t := by
          rw [hexp]
          rfl

/-- The two-sided matrix Bernstein bound is nonnegative for all real parameters. -/
lemma matrixBernsteinTailBound_nonneg (n : ℕ) (σ_sq K t : ℝ) :
    0 ≤ matrixBernsteinTailBound n σ_sq K t := by
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hexp : 0 ≤ Real.exp (-(t ^ 2 / 2) / (σ_sq + K * t / 3)) :=
    le_of_lt (Real.exp_pos _)
  exact mul_nonneg (mul_nonneg htwo hn) hexp

/-- The two-sided matrix Bernstein bound is twice the one-sided bound. -/
lemma matrixBernsteinTailBound_eq_two_mul_oneSided (n : ℕ) (σ_sq K t : ℝ) :
    matrixBernsteinTailBound n σ_sq K t =
      2 * matrixBernsteinOneSidedTailBound n σ_sq K t := by
  simp only [matrixBernsteinTailBound, matrixBernsteinOneSidedTailBound]
  ring

/-- At each nonnegative threshold, the norm tail event is contained almost everywhere
under `μ` in the union of the upper and lower spectral tail events. -/
def matrixBernsteinNormEventAESubsetUpperLower {n N : ℕ} (μ : Measure Ω)
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∀ᵐ ω ∂μ,
      ω ∈ {ω | ‖matrixBernsteinSum X ω‖ ≥ t} →
        ω ∈ matrixBernsteinUpperTailEvent hn X t ∪ matrixBernsteinLowerTailEvent hn X t

private lemma probability_real_le_of_ae_subset_union {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s u v : Set Ω} {a b : ℝ}
    (hs : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ u ∪ v)
    (hu : (μ u).toReal ≤ a) (hv : (μ v).toReal ≤ b) :
    (μ s).toReal ≤ a + b := by
  have hmeasure : μ s ≤ μ u + μ v :=
    (measure_mono_ae hs).trans (measure_union_le u v)
  have hfinite : μ u + μ v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ u, measure_ne_top μ v⟩
  have hreal := ENNReal.toReal_mono hfinite hmeasure
  rw [ENNReal.toReal_add (measure_ne_top μ u) (measure_ne_top μ v)] at hreal
  linarith

/-- Under a probability measure, the matrix exponential of any real multiple of an
integrable summand is integrable when the summand is almost surely norm bounded.
The exponential is bounded on the closed ball containing the summand almost surely. -/
lemma matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound {n N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ} (i : Fin N)
    (h_X_int : Integrable (X i) μ)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ := by
  let s : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) K
  have hs : IsCompact s := by
    simpa [s] using
      (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) K)
  have hcont :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => NormedSpace.exp (l • A)) := by
    have hExp : Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → _) :=
      continuous_iff_continuousAt.mpr fun A =>
        (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
    exact hExp.comp (continuous_const_smul l)
  rcases hs.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
  have hmeas :
      AEStronglyMeasurable (fun ω => NormedSpace.exp (l • X i ω)) μ :=
    hcont.comp_aestronglyMeasurable h_X_int.aestronglyMeasurable
  exact Integrable.of_bound hmeas C
    (h_norm_bound.mono fun ω hω => by
      exact hC (X i ω) (by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hω))

/-- A nonempty a.s. norm-bounded family has a nonnegative bound. -/
lemma matrixBernstein_norm_bound_nonneg_of_index {n N : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (i : Fin N)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    0 ≤ K := by
  rcases h_norm_bound.exists with ⟨ω, hω⟩
  exact (norm_nonneg (X i ω)).trans hω

/-- Under a probability measure, the trace exponential of a fixed matrix shift plus a real
multiple of an integrable, almost surely norm-bounded summand is integrable. -/
lemma matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound {n N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (h_X_int : Integrable (X i) μ)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (H + l • X i ω))) μ := by
  let s : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) K
  have hs : IsCompact s := by
    simpa [s] using
      (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) K)
  have hinside :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => H + l • A) :=
    continuous_const.add (continuous_const_smul l)
  have hexp :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => NormedSpace.exp A) :=
    continuous_iff_continuousAt.mpr fun A =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
  have htrace :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => Matrix.trace A) := by
    fun_prop
  have hcont :
      Continuous
        (fun A : Matrix (Fin n) (Fin n) ℝ =>
          Matrix.trace (NormedSpace.exp (H + l • A))) :=
    htrace.comp (hexp.comp hinside)
  rcases hs.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
  have hmeas :
      AEStronglyMeasurable
        (fun ω => Matrix.trace (NormedSpace.exp (H + l • X i ω))) μ :=
    hcont.comp_aestronglyMeasurable h_X_int.aestronglyMeasurable
  exact Integrable.of_bound hmeas C
    (h_norm_bound.mono fun ω hω => by
      exact hC (X i ω) (by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hω))

/-- For a Hermitian shift and an integrable, almost surely Hermitian and norm-bounded
summand, Lieb’s inequality bounds the expectation of the shifted trace exponential
by the trace exponential of the shift plus the logarithm of the individual matrix MGF. -/
theorem matrixBernstein_lieb_one_step_of_integrable_norm_bound {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (hH : H.IsHermitian)
    (h_X_int : Integrable (X i) μ)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∫ ω, Matrix.trace (NormedSpace.exp (H + l • X i ω)) ∂μ ≤
      Matrix.trace
        (NormedSpace.exp (H + CFC.log (matrixBernsteinIndividualMgf μ X l i))) := by
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hZ_symmetric : ∀ᵐ ω ∂μ, (l • X i ω).IsHermitian :=
    hX_symmetric.mono fun _ hω => hω.smul hl_self
  have h_trace_int :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (H + l • X i ω))) μ :=
    matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
      (X := X) (K := K) (l := l) H i h_X_int h_norm_bound
  have h_exp_int :
      Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ :=
    matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
      (X := X) (K := K) (l := l) i h_X_int h_norm_bound
  simpa [matrixBernsteinIndividualMgf] using
    lieb_inequality_random_matrices_hdp_5_4_9
      (μ := μ) (H := H) (Z := fun ω => l • X i ω)
      hH hZ_symmetric h_trace_int h_exp_int

/-- Individual matrix MGFs are positive definite when the summand is Hermitian a.e. -/
lemma matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian {n N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {l : ℝ} (i : Fin N)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ) :
    (matrixBernsteinIndividualMgf μ X l i).PosDef := by
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hZ_symmetric : ∀ᵐ ω ∂μ, (l • X i ω).IsHermitian :=
    hX_symmetric.mono fun _ hω => hω.smul hl_self
  simpa [matrixBernsteinIndividualMgf] using
    integral_exp_posDef_of_ae_isHermitian
      (μ := μ) (Z := fun ω => l • X i ω) hZ_symmetric h_exp_int

/-- Under a finite product of probability measures, the expected shifted trace exponential
of the coordinate sum is bounded by the trace exponential of the Hermitian shift plus
the log-MGF sum. The coordinates are integrable, almost surely Hermitian and norm bounded,
and the shifted trace exponential is integrable. -/
theorem matrixBernstein_lieb_recursion_pi_with_shift {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (h_integrable :
      ∀ i, Integrable (fun A : Matrix (Fin n) (Fin n) ℝ => A) (μs i))
    (h_symmetric : ∀ i, ∀ᵐ A ∂μs i, A.IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ A ∂μs i, ‖A‖ ≤ K)
    (htrace_int :
      Integrable
        (fun p : Fin N → Matrix (Fin n) (Fin n) ℝ =>
          Matrix.trace
            (NormedSpace.exp (H + l • matrixBernsteinSum matrixBernsteinPiFamily p)))
        (Measure.pi μs)) :
    ∫ p : Fin N → Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace
          (NormedSpace.exp (H + l • matrixBernsteinSum matrixBernsteinPiFamily p))
        ∂Measure.pi μs ≤
      Matrix.trace
        (NormedSpace.exp
          (H + matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) := by
  induction N generalizing H with
  | zero =>
      simp [matrixBernsteinSum, matrixBernsteinLogMgfSum]
  | succ N ih =>
      let Mat : Type := Matrix (Fin n) (Fin n) ℝ
      let μtail : Fin N → Measure Mat := fun i => μs i.succ
      let tailLog : Mat :=
        matrixBernsteinLogMgfSum (Measure.pi μtail) matrixBernsteinPiFamily l
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Mat) (0 : Fin (N + 1))
      let ν : Measure (Mat × (Fin N → Mat)) := (μs 0).prod (Measure.pi μtail)
      let g : Mat × (Fin N → Mat) → ℝ :=
        fun z =>
          Matrix.trace
            (NormedSpace.exp
              (H + l • (z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2)))
      have htailProb (i : Fin N) : IsProbabilityMeasure (μtail i) :=
        inferInstanceAs (IsProbabilityMeasure (μs i.succ))
      have htailProductProb : IsProbabilityMeasure (Measure.pi μtail) :=
        @Measure.pi.instIsProbabilityMeasure _ _ _ _ μtail htailProb
      have hmp : MeasurePreserving e (Measure.pi μs) ν := by
        simpa [e, ν, μtail] using
          (measurePreserving_piFinSuccAbove (μ := μs) (0 : Fin (N + 1)))
      have hlog_split :
          matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l =
            CFC.log (∫ A : Mat, NormedSpace.exp (l • A) ∂μs 0) + tailLog := by
        dsimp [tailLog]
        rw [matrixBernsteinLogMgfSum_piFamily (μs := μs) (l := l),
          @matrixBernsteinLogMgfSum_piFamily n N μtail htailProb l,
          Fin.sum_univ_succ]
      have htail_integrable :
          ∀ i, Integrable (fun A : Mat => A) (μtail i) := by
        intro i
        exact h_integrable i.succ
      have htail_symmetric : ∀ i, ∀ᵐ A ∂μtail i, A.IsHermitian := by
        intro i
        exact h_symmetric i.succ
      have htail_norm_bound : ∀ i, ∀ᵐ A ∂μtail i, ‖A‖ ≤ K := by
        intro i
        exact h_norm_bound i.succ
      have htailLog : tailLog.IsHermitian := by
        classical
        dsimp [tailLog, matrixBernsteinLogMgfSum]
        refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?base ?step
        · simp
        · intro i s his hs
          rw [Finset.sum_insert his]
          have hlog :
              (CFC.log
                (matrixBernsteinIndividualMgf (Measure.pi μtail)
                  matrixBernsteinPiFamily l i)).IsHermitian :=
            (show IsSelfAdjoint
                (CFC.log
                  (matrixBernsteinIndividualMgf (Measure.pi μtail)
                    matrixBernsteinPiFamily l i)) from
              IsSelfAdjoint.log).isHermitian
          exact hlog.add hs
      have hg_meas : AEStronglyMeasurable g ν := by
        have hsum_tail :
            Continuous (fun q : Fin N → Mat => matrixBernsteinSum matrixBernsteinPiFamily q) := by
          simp only [matrixBernsteinSum, matrixBernsteinPiFamily, Function.eval]
          fun_prop
        have hsum :
            Continuous (fun z : Mat × (Fin N → Mat) =>
              z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2) :=
          continuous_fst.add (hsum_tail.comp continuous_snd)
        have hinside :
            Continuous (fun z : Mat × (Fin N → Mat) =>
              H + l • (z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2)) :=
          continuous_const.add ((continuous_const_smul l).comp hsum)
        have hexp :
            Continuous (fun z : Mat × (Fin N → Mat) =>
              NormedSpace.exp
                (H + l • (z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2))) := by
          have hExp : Continuous (NormedSpace.exp : Mat → _) :=
            continuous_iff_continuousAt.mpr fun A =>
              (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
          exact hExp.comp hinside
        have htrace : Continuous (fun A : Mat => Matrix.trace A) := by
          fun_prop
        exact (htrace.comp hexp).aestronglyMeasurable
      have hcomp_int : Integrable (g ∘ e) (Measure.pi μs) := by
        convert htrace_int using 1
        ext p
        simp [g, e, Mat, matrixBernsteinSum, Fin.sum_univ_succ, Fin.tail_def, smul_add]
      have hν_int : Integrable g ν :=
        (hmp.integrable_comp hg_meas).1 hcomp_int
      -- Local instance justification (proof-local temporary data): Fubini requires the tail product to be SFinite, using its probability witness from the restricted marginals.
      haveI : IsProbabilityMeasure (Measure.pi μtail) := htailProductProb
      have hsection_int :
          ∀ᵐ A ∂μs 0, Integrable (fun q : Fin N → Mat => g (A, q)) (Measure.pi μtail) :=
        hν_int.prod_right_ae
      have hright_int :
          Integrable
            (fun A : Mat =>
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A))) (μs 0) := by
        let Xid : Fin 1 → Mat → Mat := fun _ A => A
        exact matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
          (μ := μs 0) (X := Xid) (K := K) (l := l)
          (H := H + tailLog) (i := 0)
          (by simpa [Xid] using h_integrable 0)
          (by simpa [Xid] using h_norm_bound 0)
      have hinner_le :
          (fun A : Mat => ∫ q : Fin N → Mat, g (A, q) ∂Measure.pi μtail) ≤ᵐ[μs 0]
            fun A : Mat => Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) := by
        filter_upwards [h_symmetric 0, hsection_int] with A hA hA_int
        have hshift : (H + l • A).IsHermitian := by
          have hl_self : IsSelfAdjoint l := by
            rw [isSelfAdjoint_iff]
            simp
          exact hH.add (hA.smul hl_self)
        have htail :=
          @ih μtail htailProb (H + l • A) hshift
            htail_integrable htail_symmetric htail_norm_bound
            (by
              refine hA_int.congr ?_
              filter_upwards with q
              simp [g, smul_add, add_assoc])
        simpa [g, tailLog, smul_add, add_assoc, add_comm, add_left_comm] using htail
      have hfirst :
          ∫ A : Mat, ∫ q : Fin N → Mat, g (A, q) ∂Measure.pi μtail ∂μs 0 ≤
            ∫ A : Mat,
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) ∂μs 0 :=
        integral_mono_ae hν_int.integral_prod_left hright_int hinner_le
      have hsecond :
          ∫ A : Mat,
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) ∂μs 0 ≤
            Matrix.trace
              (NormedSpace.exp
                (H + tailLog + CFC.log (∫ A : Mat, NormedSpace.exp (l • A) ∂μs 0))) := by
        let Xid : Fin 1 → Mat → Mat := fun _ A => A
        have hraw :=
          matrixBernstein_lieb_one_step_of_integrable_norm_bound
            (μ := μs 0) (X := Xid) (K := K) (l := l)
            (H := H + tailLog) (i := (0 : Fin 1))
            (hH.add htailLog)
            (by simpa [Xid] using h_integrable 0)
            (by simpa [Xid] using h_symmetric 0)
            (by simpa [Xid] using h_norm_bound 0)
        simpa [Xid, matrixBernsteinIndividualMgf, Mat] using hraw
      calc
        ∫ p : Fin (N + 1) → Mat,
            Matrix.trace
              (NormedSpace.exp
                (H + l • matrixBernsteinSum matrixBernsteinPiFamily p)) ∂Measure.pi μs =
            ∫ z : Mat × (Fin N → Mat), g z ∂ν := by
              calc
                ∫ p : Fin (N + 1) → Mat,
                    Matrix.trace
                      (NormedSpace.exp
                        (H + l • matrixBernsteinSum matrixBernsteinPiFamily p))
                    ∂Measure.pi μs =
                    ∫ p : Fin (N + 1) → Mat, g (e p) ∂Measure.pi μs := by
                      simp [g, e, Mat, matrixBernsteinSum, Fin.sum_univ_succ,
                        Fin.tail_def, smul_add]
                _ = ∫ z : Mat × (Fin N → Mat), g z ∂ν := hmp.integral_comp' g
        _ = ∫ A : Mat, ∫ q : Fin N → Mat, g (A, q) ∂Measure.pi μtail ∂μs 0 := by
              rw [integral_prod g hν_int]
        _ ≤ ∫ A : Mat,
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) ∂μs 0 := hfirst
        _ ≤ Matrix.trace
              (NormedSpace.exp
                (H + tailLog + CFC.log (∫ A : Mat, NormedSpace.exp (l • A) ∂μs 0))) :=
              hsecond
        _ = Matrix.trace
              (NormedSpace.exp
                (H + matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) := by
              rw [hlog_split]
              congr 2
              ac_rfl

/-- For independent, integrable, almost surely Hermitian and uniformly norm-bounded
summands with integrable trace exponential, the trace MGF is at most the trace exponential
of the log-MGF sum. The joint law identifies the expected trace and individual MGFs
with the corresponding integrals on the product of the marginal laws. -/
theorem matrixBernstein_lieb_recursion_of_independent {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (htrace_int :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ) :
    matrixBernsteinTraceMgf μ X l ≤
      Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)) := by
  let Mat : Type := Matrix (Fin n) (Fin n) ℝ
  let μs : Fin N → Measure Mat := fun i => μ.map (X i)
  let φ : Ω → Fin N → Mat := fun ω i => X i ω
  let g : (Fin N → Mat) → ℝ :=
    fun p => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum matrixBernsteinPiFamily p))
  have hX_ae : ∀ i, AEMeasurable (X i) μ := by
    intro i
    exact (h_integrable i).aestronglyMeasurable.aemeasurable
  have hμsProb (i : Fin N) : IsProbabilityMeasure (μs i) :=
    Measure.isProbabilityMeasure_map (hX_ae i)
  have hφ : AEMeasurable φ μ :=
    AEMeasurable.of_eval hX_ae
  have hmap_eq : μ.map φ = Measure.pi μs := by
    unfold MatrixBernsteinIndependent at h_independent
    simpa [φ, μs, Mat] using
      (iIndepFun.map_fun_eq_pi_map hX_ae h_independent)
  have h_integrable_map :
      ∀ i, Integrable (fun A : Mat => A) (μs i) := by
    intro i
    have h_id : AEStronglyMeasurable (fun A : Mat => A) (μ.map (X i)) :=
      aestronglyMeasurable_id
    simpa [μs, Function.comp_def] using
      (integrable_map_measure h_id (hX_ae i)).2 (h_integrable i)
  have h_symmetric_map : ∀ i, ∀ᵐ A ∂μs i, A.IsHermitian := by
    intro i
    simpa [μs] using
      (ae_map_iff (hX_ae i) (p := fun A : Mat => A.IsHermitian)
        Matrix.measurableSet_isHermitian).2 (hX_symmetric i)
  have h_norm_bound_map : ∀ i, ∀ᵐ A ∂μs i, ‖A‖ ≤ K := by
    intro i
    simpa [μs] using
      (ae_map_iff (hX_ae i) (p := fun A : Mat => ‖A‖ ≤ K)
        Matrix.measurableSet_opNorm_le).2 (h_norm_bound i)
  have hg : AEStronglyMeasurable g (μ.map φ) := by
    have hsum :
        Continuous (fun p : Fin N → Mat => matrixBernsteinSum matrixBernsteinPiFamily p) := by
      simp only [matrixBernsteinSum, matrixBernsteinPiFamily, Function.eval]
      fun_prop
    have hinside :
        Continuous (fun p : Fin N → Mat =>
          l • matrixBernsteinSum matrixBernsteinPiFamily p) :=
      (continuous_const_smul l).comp hsum
    have hexp :
        Continuous (fun p : Fin N → Mat =>
          NormedSpace.exp (l • matrixBernsteinSum matrixBernsteinPiFamily p)) := by
      have hExp : Continuous (NormedSpace.exp : Mat → _) :=
        continuous_iff_continuousAt.mpr fun A =>
          (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
      exact hExp.comp hinside
    have htrace : Continuous (fun A : Mat => Matrix.trace A) := by
      fun_prop
    exact (htrace.comp hexp).aestronglyMeasurable
  have htrace_comp_int : Integrable (g ∘ φ) μ := by
    convert htrace_int using 1
    ext ω
    simp [g, φ, matrixBernsteinSum]
  have hmap_int : Integrable g (μ.map φ) :=
    (integrable_map_measure hg hφ).2 htrace_comp_int
  have hprod_int : Integrable g (Measure.pi μs) := by
    rwa [← hmap_eq]
  have hprod_int_shift :
      Integrable
        (fun p : Fin N → Mat =>
          Matrix.trace
            (NormedSpace.exp ((0 : Mat) + l • matrixBernsteinSum matrixBernsteinPiFamily p)))
        (Measure.pi μs) := by
    simpa [g] using hprod_int
  have hprod_bound :
      matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) := by
    simpa [matrixBernsteinTraceMgf] using
      (@matrixBernstein_lieb_recursion_pi_with_shift n N μs hμsProb K l
        (0 : Mat) (by simp)
        h_integrable_map h_symmetric_map h_norm_bound_map hprod_int_shift)
  have hmgf_eq :
      ∀ i,
        matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
          matrixBernsteinIndividualMgf μ X l i := by
    intro i
    let f : Mat → Mat := fun A => NormedSpace.exp (l • A)
    have hf_meas : AEStronglyMeasurable f (μ.map (X i)) := by
      have hExp : Continuous (NormedSpace.exp : Mat → _) :=
        continuous_iff_continuousAt.mpr fun A =>
          (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
      exact (hExp.comp (continuous_const_smul l)).aestronglyMeasurable
    calc
      matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
          ∫ A : Mat, NormedSpace.exp (l • A) ∂μs i := by
            exact @matrixBernsteinIndividualMgf_piFamily n N μs hμsProb l i
      _ = ∫ ω, NormedSpace.exp (l • X i ω) ∂μ := by
            simpa [μs, f, Mat] using integral_map (hX_ae i) hf_meas
      _ = matrixBernsteinIndividualMgf μ X l i := rfl
  have hlog_eq :
      matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l =
        matrixBernsteinLogMgfSum μ X l := by
    unfold matrixBernsteinLogMgfSum
    exact Finset.sum_congr rfl fun i _ => by rw [hmgf_eq i]
  have htrace_eq :
      matrixBernsteinTraceMgf μ X l =
        matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l := by
    calc
      matrixBernsteinTraceMgf μ X l = ∫ ω, g (φ ω) ∂μ := by
          simp [matrixBernsteinTraceMgf, g, φ, matrixBernsteinSum]
      _ = ∫ p : Fin N → Mat, g p ∂μ.map φ := by
          exact (integral_map hφ hg).symm
      _ = ∫ p : Fin N → Mat, g p ∂Measure.pi μs := by
          rw [hmap_eq]
      _ = matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l := by
          simp [matrixBernsteinTraceMgf, g]
  calc
    matrixBernsteinTraceMgf μ X l =
        matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l := htrace_eq
    _ ≤ Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) :=
        hprod_bound
    _ = Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)) := by
        rw [hlog_eq]

/-- For a centered summand with integrable value, square and exponential, an almost-everywhere
Loewner envelope `exp(λX) ⪯ 1 + λX + gX²` and the bound
`1 + g E X² ⪯ exp(g E X²)` imply `E exp(λX) ⪯ exp(g E X²)`. -/
theorem matrixBernsteinIndividualMgf_le_of_quadratic_envelope {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {l g : ℝ}
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (h_envelope :
      ∀ᵐ ω ∂μ,
        NormedSpace.exp (l • X i ω) ≤
          1 + l • X i ω + g • (X i ω) ^ 2)
    (hone_add_le_exp :
      1 + g • (∫ ω, (X i ω) ^ 2 ∂μ) ≤
        NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  let Q : Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun ω => 1 + l • X i ω + g • (X i ω) ^ 2
  have hQ_int : Integrable Q μ := by
    exact ((integrable_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).add
      (h_X_int.smul l)).add (h_X2_int.smul g)
  have hintegral_le :
      (∫ ω, NormedSpace.exp (l • X i ω) ∂μ) ≤ ∫ ω, Q ω ∂μ :=
    Matrix.integral_mono_ae h_exp_int hQ_int
      (by simpa [Q] using h_envelope)
  have hQ_integral :
      (∫ ω, Q ω ∂μ) = 1 + g • ∫ ω, (X i ω) ^ 2 ∂μ := by
    calc
      (∫ ω, Q ω ∂μ)
          = ∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) + l • X i ω +
              g • (X i ω) ^ 2 ∂μ := by
            rfl
      _ = (∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) + l • X i ω ∂μ) +
            ∫ ω, g • (X i ω) ^ 2 ∂μ := by
            simpa using
              (integral_add
                (μ := μ)
                (f := fun ω =>
                  (1 : Matrix (Fin n) (Fin n) ℝ) + l • X i ω)
                (g := fun ω => g • (X i ω) ^ 2)
                ((integrable_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).add
                  (h_X_int.smul l)) (h_X2_int.smul g))
      _ = (∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) ∂μ) +
            ∫ ω, l • X i ω ∂μ + ∫ ω, g • (X i ω) ^ 2 ∂μ := by
            simpa [add_assoc] using
              congrArg (fun A => A + ∫ ω, g • (X i ω) ^ 2 ∂μ)
                (integral_add
                  (μ := μ)
                  (f := fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
                  (g := fun ω => l • X i ω)
                  (integrable_const (c := (1 : Matrix (Fin n) (Fin n) ℝ)))
                  (h_X_int.smul l))
      _ = 1 + l • (∫ ω, X i ω ∂μ) + g • ∫ ω, (X i ω) ^ 2 ∂μ := by
            rw [integral_const, probReal_univ, one_smul, integral_smul, integral_smul]
      _ = 1 + g • ∫ ω, (X i ω) ^ 2 ∂μ := by
            rw [h_mean_zero]
            simp
  calc
    matrixBernsteinIndividualMgf μ X l i =
        ∫ ω, NormedSpace.exp (l • X i ω) ∂μ := rfl
    _ ≤ ∫ ω, Q ω ∂μ := hintegral_le
    _ = 1 + g • ∫ ω, (X i ω) ^ 2 ∂μ := hQ_integral
    _ ≤ NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := hone_add_le_exp

omit [MeasurableSpace Ω] in
private lemma one_add_smul_le_exp_smul_of_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : ℝ}
    (hA : A.PosSemidef) (hg : 0 ≤ g) :
    1 + g • A ≤ NormedSpace.exp (g • A) :=
  Matrix.one_add_le_exp_of_posSemidef (hA.smul hg)

/-- For a centered, almost surely Hermitian summand with integrable value, square and
exponential, a quadratic Loewner envelope of nonnegative rate `g` bounds the
individual matrix MGF by `exp(g E Xᵢ²)`. -/
theorem matrixBernsteinIndividualMgf_le_of_quadratic_envelope_nonneg {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {l g : ℝ}
    (hg : 0 ≤ g)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_envelope :
      ∀ᵐ ω ∂μ,
        NormedSpace.exp (l • X i ω) ≤
          1 + l • X i ω + g • (X i ω) ^ 2) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  have hV_pos :
      (∫ ω, (X i ω) ^ 2 ∂μ).PosSemidef :=
    Matrix.integral_posSemidef_of_ae h_X2_int
      (matrixBernsteinVarianceSummand_sq_posSemidef_ae i hX_symmetric)
  exact matrixBernsteinIndividualMgf_le_of_quadratic_envelope μ X i
    h_exp_int h_X_int h_X2_int h_mean_zero h_envelope
    (one_add_smul_le_exp_smul_of_posSemidef hV_pos hg)

/-- A.e. pointwise quadratic envelope for one matrix Bernstein summand. -/
lemma matrixBernstein_quadratic_envelope_ae_of_spectral_envelope {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (i : Fin N) {K l g : ℝ} (hK : 0 ≤ K)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    ∀ᵐ ω ∂μ,
      NormedSpace.exp (l • X i ω) ≤
        1 + l • X i ω + g • (X i ω) ^ 2 := by
  filter_upwards [hX_symmetric, h_norm_bound] with ω hω_symm hω_norm
  exact Matrix.exp_smul_le_quadratic_of_spectral_envelope hω_symm hK hω_norm hscalar

/-- For a centered, integrable, almost surely Hermitian summand with norm at most `K`
almost surely and integrable square and exponential, a scalar quadratic bound on
`[-K,K]` with nonnegative rate `g` gives `E exp(λXᵢ) ⪯ exp(g E Xᵢ²)`. -/
theorem matrixBernsteinIndividualMgf_le_of_scalar_quadratic_envelope_nonneg {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {K l g : ℝ}
    (hg : 0 ≤ g) (hK : 0 ≤ K)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  exact matrixBernsteinIndividualMgf_le_of_quadratic_envelope_nonneg μ X i
    hg h_exp_int h_X_int h_X2_int h_mean_zero hX_symmetric
    (matrixBernstein_quadratic_envelope_ae_of_spectral_envelope i hK hX_symmetric
      h_norm_bound hscalar)

/-- A scalar Bernstein envelope on `[-K,K]` with nonnegative denominator gives the
individual MGF bound for a centered, almost surely Hermitian, norm-bounded summand
with integrable value and square. -/
theorem matrixBernsteinIndividualMgf_le_of_mgfRate_scalar_envelope {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {K l : ℝ}
    (hden : 0 ≤ 1 - |l| * K / 3) (hK : 0 ≤ K)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar :
      ∀ x : ℝ, |x| ≤ K →
        Real.exp (l * x) ≤ 1 + l * x + matrixBernsteinMgfRate K l * x ^ 2) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp
        (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  exact matrixBernsteinIndividualMgf_le_of_scalar_quadratic_envelope_nonneg
    μ X i (matrixBernsteinMgfRate_nonneg hden) hK
    h_exp_int h_X_int h_X2_int h_mean_zero hX_symmetric h_norm_bound hscalar

/-- The individual matrix MGF of a centered, almost surely Hermitian summand bounded by
`K` is at most `exp(g(λ) E Xᵢ²)` when the summand and its square are integrable and
the Bernstein rate denominator is positive. -/
theorem matrixBernsteinIndividualMgf_le_of_mgfRate {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {K l : ℝ}
    (hden : 0 < 1 - |l| * K / 3) (hK : 0 ≤ K)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp
        (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  exact matrixBernsteinIndividualMgf_le_of_mgfRate_scalar_envelope μ X i
    hden.le hK h_exp_int h_X_int h_X2_int h_mean_zero hX_symmetric h_norm_bound
    (fun x hx => matrixBernstein_scalar_mgfRate_envelope (K := K) (l := l) hden hx)

/-- A scalar Bernstein envelope on `[-K,K]` gives the individual matrix MGF bound
for every centered, almost surely Hermitian, norm-bounded summand with integrable
value and square, provided the rate denominator is nonnegative. -/
theorem matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hden : 0 ≤ 1 - |l| * K / 3) (hK : 0 ≤ K)
    (h_exp_int : ∀ i, Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : ∀ i, Integrable (X i) μ)
    (h_X2_int : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar :
      ∀ x : ℝ, |x| ≤ K →
        Real.exp (l * x) ≤ 1 + l * x + matrixBernsteinMgfRate K l * x ^ 2) :
    ∀ i,
      matrixBernsteinIndividualMgf μ X l i ≤
        NormedSpace.exp
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  intro i
  exact matrixBernsteinIndividualMgf_le_of_mgfRate_scalar_envelope μ X i
    hden hK (h_exp_int i) (h_X_int i) (h_X2_int i) (h_mean_zero i)
    (hX_symmetric i) (h_norm_bound i) hscalar

/-- For a positive Bernstein rate denominator, each centered, almost surely Hermitian,
norm-bounded summand with integrable value and square has individual matrix MGF
at most `exp(g(λ) E Xᵢ²)`. -/
theorem matrixBernsteinIndividualMgf_bounds_of_mgfRate {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hden : 0 < 1 - |l| * K / 3) (hK : 0 ≤ K)
    (h_exp_int : ∀ i, Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : ∀ i, Integrable (X i) μ)
    (h_X2_int : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∀ i,
      matrixBernsteinIndividualMgf μ X l i ≤
        NormedSpace.exp
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  intro i
  exact matrixBernsteinIndividualMgf_le_of_mgfRate μ X i
    hden hK (h_exp_int i) (h_X_int i) (h_X2_int i) (h_mean_zero i)
    (hX_symmetric i) (h_norm_bound i)

/-- The trace integrand in the matrix Laplace transform is nonnegative a.e. -/
lemma matrixBernstein_trace_exp_nonneg_ae_of_sum_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXsum : ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian) (l : ℝ) :
    0 ≤ᵐ[μ] fun ω =>
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) := by
  filter_upwards [hXsum] with ω hω
  have hl : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  exact Matrix.trace_exp_nonneg_of_isHermitian (hω.smul hl)

/-- If the trace exponential is nonnegative almost everywhere, integrable under `μ`,
and dominates `exp(λt)` almost everywhere on the upper spectral tail, a trace-MGF
bound `B` gives `P{λmax(S) ≥ t} ≤ exp(-λt) B` by Markov’s inequality. -/
theorem matrixBernstein_upperTail_le_of_trace_mgf_bound {n N : ℕ}
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {l t B : ℝ}
    (htrace_nonneg : 0 ≤ᵐ[μ]
      fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)))
    (htrace_int : Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ)
    (hdom : ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (l * t) ≤
          Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)))
    (hmgf : matrixBernsteinTraceMgf μ X l ≤ B) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤ Real.exp (-(l * t)) * B := by
  let f : Ω → ℝ := fun ω =>
    Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))
  let ε : ℝ := Real.exp (l * t)
  let s : Set Ω := matrixBernsteinUpperTailEvent hn X t
  let r : Set Ω := {ω | ε ≤ f ω}
  have hεpos : 0 < ε := Real.exp_pos _
  have hs_le_r : μ s ≤ μ r := by
    apply measure_mono_ae
    filter_upwards [hdom] with ω hω hωs
    exact hω hωs
  have hs_real_le_r : (μ s).toReal ≤ μ.real r := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ r) hs_le_r
  have hmarkov : ε * μ.real r ≤ ∫ ω, f ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := f)
      (by simpa [f] using htrace_nonneg) (by simpa [f] using htrace_int) ε
  have hs_mul_le : ε * (μ s).toReal ≤ ∫ ω, f ω ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left hs_real_le_r (le_of_lt hεpos)
    exact hmul.trans hmarkov
  have hs_le_integral : (μ s).toReal ≤ ε⁻¹ * (∫ ω, f ω ∂μ) :=
    (le_inv_mul_iff₀ hεpos).mpr hs_mul_le
  have hs_le_B : (μ s).toReal ≤ ε⁻¹ * B := by
    exact hs_le_integral.trans
      (mul_le_mul_of_nonneg_left (by simpa [f, matrixBernsteinTraceMgf] using hmgf)
        (inv_nonneg.mpr (le_of_lt hεpos)))
  simpa [s, ε, f, Real.exp_neg, mul_comm, mul_left_comm, mul_assoc] using hs_le_B

/-- For positive variance and nonnegative norm bound and threshold, an integrable,
almost everywhere nonnegative trace exponential that dominates the threshold
exponential on the upper tail gives the one-sided Bernstein bound when its
trace MGF satisfies the dimension-scaled estimate at the optimizing tilt. -/
theorem matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda {n N : ℕ}
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ_sq K t : ℝ}
    (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (htrace_nonneg : 0 ≤ᵐ[μ]
      fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω)))
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω))) μ)
    (hdom : ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (matrixBernsteinOptimizingLambda σ_sq K t * t) ≤
          Matrix.trace
            (NormedSpace.exp
              (matrixBernsteinOptimizingLambda σ_sq K t • matrixBernsteinSum X ω)))
    (hmgf :
      matrixBernsteinTraceMgf μ X (matrixBernsteinOptimizingLambda σ_sq K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) *
              σ_sq)) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n σ_sq K t := by
  have htail :=
    matrixBernstein_upperTail_le_of_trace_mgf_bound
      hn X μ
      (l := matrixBernsteinOptimizingLambda σ_sq K t)
      (t := t)
      (B := (n : ℝ) *
        Real.exp
          (matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) * σ_sq))
      htrace_nonneg htrace_int hdom hmgf
  rwa [matrixBernstein_optimizedTraceMgfBound_eq_oneSided n hσ hK ht] at htail

/-- At a nonnegative threshold, the union bound gives the two-sided Bernstein bound
from the two signed spectral tail bounds and almost-sure inclusion of the norm tail
in their union. -/
theorem matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae {n N : ℕ}
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ_sq K t : ℝ} (ht : 0 ≤ t)
    (hsubset : matrixBernsteinNormEventAESubsetUpperLower μ hn X)
    (hupper :
      (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
        matrixBernsteinOneSidedTailBound n σ_sq K t)
    (hlower :
      (μ (matrixBernsteinLowerTailEvent hn X t)).toReal ≤
        matrixBernsteinOneSidedTailBound n σ_sq K t) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n σ_sq K t := by
  have hprob :=
    probability_real_le_of_ae_subset_union (μ := μ)
      (s := {ω | ‖matrixBernsteinSum X ω‖ ≥ t})
      (u := matrixBernsteinUpperTailEvent hn X t)
      (v := matrixBernsteinLowerTailEvent hn X t)
      (a := matrixBernsteinOneSidedTailBound n σ_sq K t)
      (b := matrixBernsteinOneSidedTailBound n σ_sq K t)
      (hsubset t ht) hupper hlower
  calc
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal
        ≤ matrixBernsteinOneSidedTailBound n σ_sq K t +
          matrixBernsteinOneSidedTailBound n σ_sq K t := hprob
    _ = matrixBernsteinTailBound n σ_sq K t := by
          rw [matrixBernsteinTailBound_eq_two_mul_oneSided]
          ring

/-- On a Hermitian matrix of positive dimension the total eigenvalue function returns
the first eigenvalue in decreasing order. -/
@[simp]
lemma matrixLargestEigenvalue_of_isHermitian {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    matrixLargestEigenvalue hn A =
      hA.eigenvalues₀ ⟨0, by simpa using hn⟩ := by
  unfold matrixLargestEigenvalue
  rw [dite_eq_left hA]

omit [MeasurableSpace Ω] in
/-- The trace exponential dominates the exponential of the largest eigenvalue. -/
lemma exp_largestEigenvalue_le_trace_exp {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Real.exp (matrixLargestEigenvalue hn A) ≤ Matrix.trace (NormedSpace.exp A) := by
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  have htrace : Matrix.trace (NormedSpace.exp A) = Matrix.spectralTrace hA Real.exp := by
    rw [← CFC.real_exp_eq_normedSpace_exp (a := A)
      (ha := (show IsSelfAdjoint A from hA))]
    exact Matrix.trace_cfc_eq_spectralTrace hA Real.exp
  rw [htrace]
  rw [matrixLargestEigenvalue_of_isHermitian hn hA]
  unfold Matrix.spectralTrace
  exact Finset.single_le_sum (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i0)

/--
The deterministic dimension-factor reduction in the trace-MGF proof.

The remaining hypothesis is the Lieb-recursion/individual-MGF estimate
`E tr exp(λS) ≤ tr exp(g(λ) V)`, where `V = ∑ᵢ E Xᵢ²`.
-/
theorem matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hV : (matrixBernsteinVarianceMatrix μ X).IsHermitian)
    (hg : 0 ≤ matrixBernsteinMgfRate K l)
    (htrace_bound :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace
          (NormedSpace.exp (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X))) :
    matrixBernsteinTraceMgf μ X l ≤
      (n : ℝ) * Real.exp (matrixBernsteinMgfRate K l * matrixBernsteinVarianceProxy μ X) := by
  exact htrace_bound.trans
    (by
      simpa only [matrixBernsteinVarianceProxy, Fintype.card_fin] using
        Matrix.trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian hV
          (g := matrixBernsteinMgfRate K l) hg)

/-- The log-MGF sum is Hermitian when every individual matrix MGF is positive definite. -/
lemma matrixBernsteinLogMgfSum_isHermitian {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ)
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef) :
    (matrixBernsteinLogMgfSum μ X l).IsHermitian := by
  classical
  unfold matrixBernsteinLogMgfSum
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?base ?step
  · simp
  · intro i s his hs
    rw [Finset.sum_insert his]
    have hM : IsSelfAdjoint (matrixBernsteinIndividualMgf μ X l i) :=
      (hindividual_pos i).isHermitian
    have hlog : (CFC.log (matrixBernsteinIndividualMgf μ X l i)).IsHermitian :=
      (show IsSelfAdjoint (CFC.log (matrixBernsteinIndividualMgf μ X l i)) from
        IsSelfAdjoint.log).isHermitian
    exact hlog.add hs

/-- If the individual matrix MGFs are positive definite and bounded in Loewner order by
`exp(g(λ) E Xᵢ²)`, the log-MGF sum is at most `g(λ) ∑ᵢ E Xᵢ²` for almost surely
Hermitian summands with integrable squares. -/
theorem matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinLogMgfSum μ X l ≤
      matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X := by
  classical
  have hterm :
      ∀ i,
        CFC.log (matrixBernsteinIndividualMgf μ X l i) ≤
          matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ := by
    intro i
    have hVi : (∫ ω, (X i ω) ^ 2 ∂μ).IsHermitian :=
      matrixBernsteinVarianceSummand_integral_isHermitian i
        (h_square_integrable i) (hX_symmetric i)
    have hg_self : IsSelfAdjoint (matrixBernsteinMgfRate K l) := by
      rw [isSelfAdjoint_iff]
      simp
    have hlog_le :
        CFC.log (matrixBernsteinIndividualMgf μ X l i) ≤
          CFC.log
            (NormedSpace.exp
              (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :=
      Matrix.cfc_log_le_log_of_le_posDef
        (X := matrixBernsteinIndividualMgf μ X l i)
        (Y := NormedSpace.exp
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ))
        (hindividual_pos i) (hindividual_mgf_bound i)
    have hlog_exp :
        CFC.log
            (NormedSpace.exp
              (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) =
          matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ := by
      exact CFC.log_exp
        (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)
        (ha := (show IsSelfAdjoint
          (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) from
          hVi.smul hg_self))
    rwa [hlog_exp] at hlog_le
  have hsum :
      (∑ i : Fin N, CFC.log (matrixBernsteinIndividualMgf μ X l i)) ≤
        ∑ i : Fin N, matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ :=
    Finset.sum_le_sum fun i _ => hterm i
  calc
    matrixBernsteinLogMgfSum μ X l =
        ∑ i : Fin N, CFC.log (matrixBernsteinIndividualMgf μ X l i) := by
          rfl
    _ ≤ ∑ i : Fin N, matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ := hsum
    _ = matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X := by
          simp [matrixBernsteinVarianceMatrix, Finset.smul_sum]

/-- Given the Lieb trace estimate, positive-definite individual MGFs and their
Loewner bounds yield a trace-MGF bound by the trace exponential of the scaled
variance matrix for almost surely Hermitian summands with integrable squares. -/
theorem matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds {n N : ℕ}
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hindividual_pos : ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)))
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinTraceMgf μ X l ≤
      Matrix.trace
        (NormedSpace.exp (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X)) := by
  have hlog_herm :
      (matrixBernsteinLogMgfSum μ X l).IsHermitian :=
    matrixBernsteinLogMgfSum_isHermitian μ X l hindividual_pos
  have hV : (matrixBernsteinVarianceMatrix μ X).IsHermitian :=
    matrixBernsteinVarianceMatrix_isHermitian_ae h_square_integrable hX_symmetric
  have hg_self : IsSelfAdjoint (matrixBernsteinMgfRate K l) := by
    rw [isSelfAdjoint_iff]
    simp
  have hlog_le :
      matrixBernsteinLogMgfSum μ X l ≤
        matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X :=
    matrixBernsteinLogMgfSum_le_mgfRate_smul_varianceMatrix μ X
      hindividual_pos h_square_integrable hX_symmetric hindividual_mgf_bound
  exact hlieb_recursion.trans
    (by
      simpa using
        Matrix.trace_exp_monotone_of_le hlog_herm (hV.smul hg_self) hlog_le)

omit [MeasurableSpace Ω] in
/-- The largest eigenvalue of `l • A` is at least `l` times the largest eigenvalue of `A`. -/
lemma mul_largestEigenvalue_le_largestEigenvalue_smul {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (l : ℝ) :
    l * matrixLargestEigenvalue hn A ≤ matrixLargestEigenvalue hn (l • A) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →ₗ[ℝ] E := A.toEuclideanLin
  let B : Matrix (Fin n) (Fin n) ℝ := l • A
  let LB : E →ₗ[ℝ] E := B.toEuclideanLin
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  let hLsymm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hB : B.IsHermitian := hA.smul hl_self
  let hBsymm : LB.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let x0 : E := hLsymm.eigenvectorBasis finrank_euclideanSpace i0
  have hx0 : x0 ≠ 0 := by
    simpa [x0] using (hLsymm.eigenvectorBasis finrank_euclideanSpace).toBasis.ne_zero i0
  have htopB : hBsymm.trailingEigenSubspace finrank_euclideanSpace i0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hBsymm.finrank_trailingEigenSubspace finrank_euclideanSpace i0]
    rw [finrank_euclideanSpace]
    simp [i0]
  have hxmem : x0 ∈ hBsymm.trailingEigenSubspace finrank_euclideanSpace i0 := by
    rw [htopB]
    trivial
  have hle := hBsymm.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
    finrank_euclideanSpace i0 hxmem hx0
  have hle_eig : LinearMap.rayleighQuotient LB x0 ≤ hB.eigenvalues₀ i0 := by
    simpa [Matrix.IsHermitian.eigenvalues₀, hBsymm] using hle
  have hle' : LinearMap.rayleighQuotient LB x0 ≤ matrixLargestEigenvalue hn B := by
    simpa [matrixLargestEigenvalue_of_isHermitian hn hB, i0] using hle_eig
  have hrayleighB : LinearMap.rayleighQuotient LB x0 = l * LinearMap.rayleighQuotient L x0 := by
    unfold LinearMap.rayleighQuotient
    simp [LB, B, L, inner_smul_left]
    ring
  have hrayleighA : LinearMap.rayleighQuotient L x0 = hA.eigenvalues₀ i0 := by
    simpa [L, x0, Matrix.IsHermitian.eigenvalues₀] using
      hLsymm.rayleighQuotient_eigenvectorBasis finrank_euclideanSpace i0
  calc
    l * matrixLargestEigenvalue hn A = l * hA.eigenvalues₀ i0 := by
      rw [matrixLargestEigenvalue_of_isHermitian hn hA]
    _ = LinearMap.rayleighQuotient LB x0 := by rw [hrayleighB, hrayleighA]
    _ ≤ matrixLargestEigenvalue hn B := hle'
    _ = matrixLargestEigenvalue hn (l • A) := rfl

omit [MeasurableSpace Ω] in
/-- For a Hermitian matrix with largest eigenvalue at least `t` and a nonnegative tilt
`l`, the trace of `exp (l • A)` dominates `exp (l * t)`. -/
lemma exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {l t : ℝ}
    (hl : 0 ≤ l) (hAt : matrixLargestEigenvalue hn A ≥ t) :
    Real.exp (l * t) ≤ Matrix.trace (NormedSpace.exp (l • A)) := by
  have hlA : l * t ≤ matrixLargestEigenvalue hn (l • A) :=
    (mul_le_mul_of_nonneg_left hAt hl).trans
      (mul_largestEigenvalue_le_largestEigenvalue_smul hn hA l)
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  exact (Real.exp_le_exp.mpr hlA).trans
    (exp_largestEigenvalue_le_trace_exp hn (hA.smul hl_self))

/--
For a real Hermitian matrix, the operator norm is bounded by the larger of the top eigenvalues of
`A` and `-A`.
-/
lemma matrix_norm_le_max_largestEigenvalue_neg {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ‖A‖ ≤ max (matrixLargestEigenvalue hn A) (matrixLargestEigenvalue hn (-A)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →ₗ[ℝ] E := A.toEuclideanLin
  let T : E →L[ℝ] E := L.toContinuousLinearMap
  let Lneg : E →ₗ[ℝ] E := (-A).toEuclideanLin
  let Tneg : E →L[ℝ] E := Lneg.toContinuousLinearMap
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  let hLsymm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hLnegSymm : Lneg.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.neg
  let lmax : ℝ := hA.eigenvalues₀ i0
  let lminNeg : ℝ := hA.neg.eigenvalues₀ i0
  let M : ℝ := max lmax lminNeg
  have htop : hLsymm.trailingEigenSubspace finrank_euclideanSpace i0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hLsymm.finrank_trailingEigenSubspace finrank_euclideanSpace i0]
    rw [finrank_euclideanSpace]
    simp [i0]
  have htop_neg : hLnegSymm.trailingEigenSubspace finrank_euclideanSpace i0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hLnegSymm.finrank_trailingEigenSubspace finrank_euclideanSpace i0]
    rw [finrank_euclideanSpace]
    simp [i0]
  have hle_nonzero : ∀ {x : E}, x ≠ 0 → T.rayleighQuotient x ≤ lmax := by
    intro x hx
    have hxmem : x ∈ hLsymm.trailingEigenSubspace finrank_euclideanSpace i0 := by
      rw [htop]
      trivial
    have hle := hLsymm.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
      finrank_euclideanSpace i0 hxmem hx
    convert hle using 1
    · simp [LinearMap.rayleighQuotient_toContinuousLinearMap, T, L]
    · simp [lmax, Matrix.IsHermitian.eigenvalues₀]
  have hle_neg_nonzero : ∀ {x : E}, x ≠ 0 → -T.rayleighQuotient x ≤ lminNeg := by
    intro x hx
    have hxmem : x ∈ hLnegSymm.trailingEigenSubspace finrank_euclideanSpace i0 := by
      rw [htop_neg]
      trivial
    have hle := hLnegSymm.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
      finrank_euclideanSpace i0 hxmem hx
    have hle' : Tneg.rayleighQuotient x ≤ lminNeg := by
      convert hle using 1
      · simp [LinearMap.rayleighQuotient_toContinuousLinearMap, Tneg, Lneg]
      · simp [lminNeg, Matrix.IsHermitian.eigenvalues₀, Lneg]
    have hTneg_eq : Tneg = -T := by
      ext y
      simp [Tneg, Lneg, T, L]
    rw [hTneg_eq, ContinuousLinearMap.rayleighQuotient_neg_apply] at hle'
    exact hle'
  have hM_nonneg : 0 ≤ M := by
    let x0 : E := hLsymm.eigenvectorBasis finrank_euclideanSpace i0
    have hx0 : x0 ≠ 0 := by
      simpa [x0] using (hLsymm.eigenvectorBasis finrank_euclideanSpace).toBasis.ne_zero i0
    have h1 := hle_nonzero (x := x0) hx0
    have h2 := hle_neg_nonzero (x := x0) hx0
    by_cases hx : 0 ≤ T.rayleighQuotient x0
    · exact hx.trans (h1.trans (le_max_left _ _))
    · have hx' : 0 ≤ -T.rayleighQuotient x0 := by linarith
      exact hx'.trans (h2.trans (le_max_right _ _))
  have hbound : ∀ x : E, |T.rayleighQuotient x| ≤ M := by
    intro x
    by_cases hx : x = 0
    · simp [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, hM_nonneg, M]
    · have hupper : T.rayleighQuotient x ≤ M := (hle_nonzero hx).trans (le_max_left _ _)
      have hnegupper : -T.rayleighQuotient x ≤ M := (hle_neg_nonzero hx).trans
        (le_max_right _ _)
      exact abs_le.mpr ⟨by linarith, hupper⟩
  have hTsymm : (T : E →ₗ[ℝ] E).IsSymmetric := by
    simpa [T, L]
  have hnormT : ‖T‖ ≤ M := by
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hTsymm]
    exact ciSup_le (by simpa [M] using hbound)
  rw [Matrix.l2_opNorm_def]
  change ‖T‖ ≤ max (matrixLargestEigenvalue hn A) (matrixLargestEigenvalue hn (-A))
  simpa [matrixLargestEigenvalue_of_isHermitian hn hA,
    matrixLargestEigenvalue_of_isHermitian hn hA.neg, T, L, M, lmax, lminNeg] using hnormT

/-- For a Hermitian matrix of positive dimension, an operator norm at least `t`
forces the largest eigenvalue of the matrix or its negative to be at least `t`. -/
lemma matrix_norm_ge_imp_largestEigenvalue_or_neg {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {t : ℝ}
    (hAt : ‖A‖ ≥ t) :
    matrixLargestEigenvalue hn A ≥ t ∨ matrixLargestEigenvalue hn (-A) ≥ t := by
  have htmax : t ≤ max (matrixLargestEigenvalue hn A) (matrixLargestEigenvalue hn (-A)) :=
    hAt.trans (matrix_norm_le_max_largestEigenvalue_neg hn hA)
  exact le_max_iff.mp htmax

/-- Almost-sure Hermitian symmetry of the sum implies that its norm tail is contained
almost surely in the union of the upper and lower spectral tails. -/
lemma matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXsum : ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian) :
    matrixBernsteinNormEventAESubsetUpperLower μ hn X := by
  intro t _ht
  filter_upwards [hXsum] with ω hω hnorm
  exact matrix_norm_ge_imp_largestEigenvalue_or_neg hn hω hnorm

/-- The finite matrix sum is Hermitian almost everywhere when every summand is
Hermitian almost everywhere under `μ`. -/
lemma matrixBernsteinSum_isHermitian_ae {n N : ℕ}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure Ω}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian := by
  classical
  have h_all : ∀ᵐ ω ∂μ, ∀ i, (X i ω).IsHermitian :=
    Filter.eventually_all.mpr hX_symmetric
  filter_upwards [h_all] with ω hω
  unfold matrixBernsteinSum
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?base ?step
  · simp
  · intro i s his hs
    rw [Finset.sum_insert his]
    exact (hω i).add hs

/-- The upper-tail event implies the trace-exponential lower bound a.e. -/
lemma matrixBernstein_upperTail_trace_exp_dominates_ae_of_sum_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXsum : ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian)
    {l t : ℝ} (hl : 0 ≤ l) :
    ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (l * t) ≤
          Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) := by
  filter_upwards [hXsum] with ω hω htail
  exact exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge hn hω hl htail

/--
For almost-everywhere Hermitian summands and a nonnegative Laplace parameter `l`,
the trace exponential of the scaled sum is at least `exp (l * t)` almost everywhere
on the upper spectral tail at threshold `t`.
-/
lemma MatrixBernstein.upperTail_exp_le_trace_ae {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    {l t : ℝ} (hl : 0 ≤ l) :
    ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (l * t) ≤
          Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) :=
  matrixBernstein_upperTail_trace_exp_dominates_ae_of_sum_isHermitian_ae hn
    (matrixBernsteinSum_isHermitian_ae (X := X) (μ := μ) hX_symmetric) hl

/-- The trace Laplace-transform integrand is nonnegative a.e. under a.e. Hermitian summands. -/
lemma matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) (l : ℝ) :
    0 ≤ᵐ[μ] fun ω =>
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) :=
  matrixBernstein_trace_exp_nonneg_ae_of_sum_isHermitian_ae
    (matrixBernsteinSum_isHermitian_ae (X := X) (μ := μ) hX_symmetric) l

/-- The a.s. summand norm bound gives an a.s. norm bound for the finite matrix sum. -/
lemma matrixBernsteinSum_norm_le_ae {n N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∀ᵐ ω ∂μ, ‖matrixBernsteinSum X ω‖ ≤ (N : ℝ) * K := by
  classical
  have h_all : ∀ᵐ ω ∂μ, ∀ i, ‖X i ω‖ ≤ K :=
    Filter.eventually_all.mpr h_norm_bound
  filter_upwards [h_all] with ω hω
  calc
    ‖matrixBernsteinSum X ω‖ = ‖∑ i : Fin N, X i ω‖ := rfl
    _ ≤ ∑ i : Fin N, ‖X i ω‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, K := Finset.sum_le_sum fun i _ => hω i
    _ = (N : ℝ) * K := by
      simp [Finset.sum_const, nsmul_eq_mul]

/--
The trace-exponential integrand is a.e. bounded when the summands are a.e. Hermitian and
uniformly norm-bounded.
-/
lemma matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∀ᵐ ω ∂μ,
      |Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))| ≤
        (n : ℝ) * Real.exp (|l| * ((N : ℝ) * K)) := by
  have hsum_symm := matrixBernsteinSum_isHermitian_ae (X := X) (μ := μ) hX_symmetric
  have hsum_norm := matrixBernsteinSum_norm_le_ae (X := X) (μ := μ) h_norm_bound
  filter_upwards [hsum_symm, hsum_norm] with ω hω_symm hω_norm
  have hl : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hnonneg :
      0 ≤ Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) :=
    Matrix.trace_exp_nonneg_of_isHermitian (hω_symm.smul hl)
  have htrace_le :
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) ≤
        (n : ℝ) * Real.exp ‖l • matrixBernsteinSum X ω‖ := by
    simpa only [Fintype.card_fin] using
      Matrix.trace_exp_le_card_mul_exp_norm_of_isHermitian (hω_symm.smul hl)
  have hnorm_smul :
      ‖l • matrixBernsteinSum X ω‖ ≤ |l| * ((N : ℝ) * K) := by
    calc
      ‖l • matrixBernsteinSum X ω‖ = |l| * ‖matrixBernsteinSum X ω‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |l| * ((N : ℝ) * K) :=
        mul_le_mul_of_nonneg_left hω_norm (abs_nonneg l)
  have htrace_bound :
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) ≤
        (n : ℝ) * Real.exp (|l| * ((N : ℝ) * K)) :=
    htrace_le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnorm_smul) (Nat.cast_nonneg n))
  simpa [abs_of_nonneg hnonneg] using htrace_bound

/--
Under a probability measure, the trace exponential of a real multiple of the finite
matrix sum is integrable when the summands are integrable, almost everywhere
Hermitian, and uniformly bounded in norm almost everywhere.
-/
lemma MatrixBernstein.integrable_trace_exp
    {n N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (h_integrable : ∀ i, Integrable (X i) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ := by
  classical
  have hsum_integrable : Integrable (fun ω => matrixBernsteinSum X ω) μ := by
    unfold matrixBernsteinSum
    exact integrable_finsetSum Finset.univ fun i _ => h_integrable i
  have hsmul :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => l • A) :=
    continuous_const_smul l
  have hexp :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => NormedSpace.exp A) :=
    continuous_iff_continuousAt.mpr fun A =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
  have htrace :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => Matrix.trace A) := by
    fun_prop
  have hmeas :
      AEStronglyMeasurable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ :=
    (htrace.comp (hexp.comp hsmul)).comp_aestronglyMeasurable
      hsum_integrable.aestronglyMeasurable
  exact Integrable.of_bound hmeas ((n : ℝ) * Real.exp (|l| * ((N : ℝ) * K)))
    (matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound
      (X := X) hX_symmetric h_norm_bound)

/-- Almost-sure Hermitian symmetry of each summand implies that the norm tail of the
sum is contained almost surely in the union of its upper and lower spectral tails. -/
lemma matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    matrixBernsteinNormEventAESubsetUpperLower μ hn X :=
  matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae hn
    (matrixBernsteinSum_isHermitian_ae (X := X) (μ := μ) hX_symmetric)

/-! ## Optimized one-sided tails from trace-MGF estimates -/

/--
The upper spectral tail of a sum of almost-everywhere Hermitian summands satisfies
the one-sided Bernstein bound when the trace exponential is integrable and the trace
MGF is at most `n exp(g(λ) σ²)` at the optimizing parameter `λ`.
-/
theorem MatrixBernstein.upperTail_le_of_trace_mgf
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (hmgf :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X)) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  have hlambda_nonneg :
      0 ≤ matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t :=
    matrixBernsteinOptimizingLambda_nonneg
      (matrixBernsteinVarianceProxy_nonneg μ X) hK ht
  exact matrixBernstein_upperTail_le_of_trace_mgf_bound_at_optimizingLambda
    hn X μ hσ hK ht
    (matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae
      (μ := μ) hX_symmetric
      (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))
    htrace_int
    (MatrixBernstein.upperTail_exp_le_trace_ae
      (μ := μ) hn hX_symmetric hlambda_nonneg)
    hmgf

/--
For almost-everywhere Hermitian summands with integrable squares, the upper spectral
tail satisfies the one-sided Bernstein bound if the trace exponential is integrable
and the trace MGF is bounded by `tr exp(g(λ) V)` at the optimizing parameter `λ`,
where `V = ∑ᵢ E Xᵢ²`.
-/
theorem MatrixBernstein.upperTail_le_of_variance_trace
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_bound :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ X))) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  have hV : (matrixBernsteinVarianceMatrix μ X).IsHermitian :=
    matrixBernsteinVarianceMatrix_isHermitian_ae h_square_integrable hX_symmetric
  have hg :
      0 ≤ matrixBernsteinMgfRate K
        (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) :=
    matrixBernsteinMgfRate_nonneg
      (le_of_lt
        (matrixBernsteinMgfRate_den_optimizingLambda_pos
          (σ_sq := matrixBernsteinVarianceProxy μ X) hσ hK ht))
  have hmgf :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X) :=
    matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound
      μ X hV hg htrace_bound
  exact MatrixBernstein.upperTail_le_of_trace_mgf
    hn X μ hσ hK ht hX_symmetric htrace_int hmgf

/--
The lower spectral tail of a sum of almost-everywhere Hermitian summands satisfies
the one-sided Bernstein bound when the trace exponential of the negated sum is
integrable and its trace MGF is at most `n exp(g(λ) σ²)` at the optimizing parameter.
-/
theorem MatrixBernstein.lowerTail_le_of_trace_mgf
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (hmgf_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X)) :
    (μ (matrixBernsteinLowerTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have hσ_neg : 0 < matrixBernsteinVarianceProxy μ Xneg := by
    simpa [Xneg] using hσ
  have htail :
      (μ (matrixBernsteinUpperTailEvent hn Xneg t)).toReal ≤
        matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ Xneg) K t :=
    MatrixBernstein.upperTail_le_of_trace_mgf
      hn Xneg μ hσ_neg hK ht hXneg_symmetric
      (by simpa [Xneg] using htrace_int_neg)
      (by simpa [Xneg] using hmgf_neg)
  simpa [Xneg] using htail

/--
For almost-everywhere Hermitian summands with integrable squares, the lower spectral
tail satisfies the one-sided Bernstein bound if the negated sum has an integrable trace
exponential and its trace MGF is bounded by the variance-matrix trace exponential at
the optimizing parameter.
-/
theorem MatrixBernstein.lowerTail_le_of_variance_trace
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (htrace_bound_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ (fun i ω => -X i ω)))) :
    (μ (matrixBernsteinLowerTailEvent hn X t)).toReal ≤
      matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have hσ_neg : 0 < matrixBernsteinVarianceProxy μ Xneg := by
    simpa [Xneg] using hσ
  have h_square_integrable_neg : ∀ i, Integrable (fun ω => (Xneg i ω) ^ 2) μ := by
    intro i
    simpa [Xneg, pow_two] using h_square_integrable i
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have htail :
      (μ (matrixBernsteinUpperTailEvent hn Xneg t)).toReal ≤
        matrixBernsteinOneSidedTailBound n (matrixBernsteinVarianceProxy μ Xneg) K t :=
    MatrixBernstein.upperTail_le_of_variance_trace
      hn Xneg μ hσ_neg hK ht h_square_integrable_neg hXneg_symmetric
      (by simpa [Xneg] using htrace_int_neg)
      (by simpa [Xneg] using htrace_bound_neg)
  simpa [Xneg] using htail

/--
For almost-everywhere Hermitian summands with positive variance proxy, the norm tail
satisfies the Bernstein bound when both signed sums have integrable trace exponentials
and trace MGFs at most `n exp(g(λ) σ²)` at the optimizing parameter.
-/
theorem MatrixBernstein.norm_tail_le_of_trace_mgf
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (hmgf :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X))
    (hmgf_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        (n : ℝ) *
          Real.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
              matrixBernsteinVarianceProxy μ X)) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  exact matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae
    hn X μ ht
    (matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae hn hX_symmetric)
    (MatrixBernstein.upperTail_le_of_trace_mgf
      hn X μ hσ hK ht hX_symmetric htrace_int hmgf)
    (MatrixBernstein.lowerTail_le_of_trace_mgf
      hn X μ hσ hK ht hX_symmetric htrace_int_neg hmgf_neg)

/--
For almost-everywhere Hermitian summands with integrable squares and positive variance
proxy, the norm tail satisfies the Bernstein bound if both signed sums have integrable
trace exponentials and trace MGFs bounded by their variance-matrix trace exponentials
at the optimizing parameter.
-/
theorem MatrixBernstein.norm_tail_le_of_variance_trace
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (htrace_bound :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ X)))
    (htrace_bound_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              matrixBernsteinVarianceMatrix μ (fun i ω => -X i ω)))) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  exact matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae
    hn X μ ht
    (matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae hn hX_symmetric)
    (MatrixBernstein.upperTail_le_of_variance_trace
      hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int htrace_bound)
    (MatrixBernstein.lowerTail_le_of_variance_trace
      hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int_neg htrace_bound_neg)

/--
For almost-everywhere Hermitian summands with integrable squares and positive variance
proxy, the norm tail satisfies the Bernstein bound given integrable trace exponentials,
Lieb recursion trace bounds, and positive-definite individual matrix MGFs with Loewner
bounds for both signs at the optimizing parameter.
-/
theorem MatrixBernstein.norm_tail_le_of_lieb_and_individual_mgf
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (hindividual_pos :
      ∀ i,
        (matrixBernsteinIndividualMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i).PosDef)
    (hindividual_pos_neg :
      ∀ i,
        (matrixBernsteinIndividualMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i).PosDef)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ X
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ (fun i ω => -X i ω)
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              ∫ ω, (X i ω) ^ 2 ∂μ))
    (hindividual_mgf_bound_neg :
      ∀ i,
        matrixBernsteinIndividualMgf μ (fun i ω => -X i ω)
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) •
              ∫ ω, ((-X i ω) ^ 2) ∂μ)) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have h_square_integrable_neg : ∀ i, Integrable (fun ω => (Xneg i ω) ^ 2) μ := by
    intro i
    simpa [Xneg, pow_two] using h_square_integrable i
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have htrace_bound :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X)) :=
    matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
      μ X hindividual_pos h_square_integrable hX_symmetric
      (by simpa [l] using hlieb_recursion)
      (by simpa [l] using hindividual_mgf_bound)
  have htrace_bound_neg :
      matrixBernsteinTraceMgf μ Xneg l ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ Xneg)) :=
    matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds
      μ Xneg
      (by simpa [Xneg, l] using hindividual_pos_neg)
      h_square_integrable_neg hXneg_symmetric
      (by simpa [Xneg, l] using hlieb_recursion_neg)
      (by simpa [Xneg, l] using hindividual_mgf_bound_neg)
  exact MatrixBernstein.norm_tail_le_of_variance_trace
    hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int htrace_int_neg
    (by simpa [l] using htrace_bound)
    (by simpa [Xneg, l] using htrace_bound_neg)

/--
For centered, almost-everywhere Hermitian summands bounded in norm by `K` with positive
variance proxy, the Bernstein norm-tail bound follows from the two signed Lieb
recursions at the optimizing parameter, the summand and exponential integrability
hypotheses, and the scalar envelope `exp(λx) ≤ 1 + λx + g(λ)x²` on `[-K, K]`.
-/
theorem MatrixBernstein.norm_tail_le_of_lieb_and_scalar_envelope
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ)
    (htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ)
    (h_exp_int :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                X i ω)) μ)
    (h_exp_int_neg :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                (-X i ω))) μ)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ X
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ (fun i ω => -X i ω)
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hscalar :
      ∀ x : ℝ, |x| ≤ K →
        Real.exp (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t * x) ≤
          1 +
            matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t * x +
              matrixBernsteinMgfRate K
                (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) *
                x ^ 2) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have hden : 0 ≤ 1 - |l| * K / 3 := by
    exact le_of_lt
      (matrixBernsteinMgfRate_den_optimizingLambda_pos
        (σ_sq := matrixBernsteinVarianceProxy μ X) hσ hK ht)
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have h_integrable_neg : ∀ i, Integrable (Xneg i) μ := by
    intro i
    simpa [Xneg] using (h_integrable i).neg
  have h_square_integrable_neg : ∀ i, Integrable (fun ω => (Xneg i ω) ^ 2) μ := by
    intro i
    simpa [Xneg, pow_two] using h_square_integrable i
  have h_mean_zero_neg : ∀ i, ∫ ω, Xneg i ω ∂μ = 0 := by
    intro i
    simp only [Xneg]
    rw [integral_neg]
    simp [h_mean_zero i]
  have h_norm_bound_neg : ∀ i, ∀ᵐ ω ∂μ, ‖Xneg i ω‖ ≤ K := by
    intro i
    exact (h_norm_bound i).mono fun _ hω => by simpa [Xneg] using hω
  have hindividual_pos :
      ∀ i, (matrixBernsteinIndividualMgf μ X l i).PosDef := by
    intro i
    exact matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian i
      (hX_symmetric i) (by simpa [l] using h_exp_int i)
  have hindividual_pos_neg :
      ∀ i, (matrixBernsteinIndividualMgf μ Xneg l i).PosDef := by
    intro i
    exact matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian i
      (X := Xneg) (hXneg_symmetric i) (by simpa [Xneg, l] using h_exp_int_neg i)
  have hindividual_mgf_bound :
      ∀ i,
        matrixBernsteinIndividualMgf μ X l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
    exact matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
      μ X hden hK
      (by intro i; simpa [l] using h_exp_int i)
      h_integrable h_square_integrable h_mean_zero hX_symmetric h_norm_bound
      (by simpa [l] using hscalar)
  have hindividual_mgf_bound_neg :
      ∀ i,
        matrixBernsteinIndividualMgf μ Xneg l i ≤
          NormedSpace.exp
            (matrixBernsteinMgfRate K l • ∫ ω, (Xneg i ω) ^ 2 ∂μ) := by
    exact matrixBernsteinIndividualMgf_bounds_of_mgfRate_scalar_envelope
      μ Xneg hden hK
      (by intro i; simpa [Xneg, l] using h_exp_int_neg i)
      h_integrable_neg h_square_integrable_neg h_mean_zero_neg hXneg_symmetric
      h_norm_bound_neg (by simpa [Xneg, l] using hscalar)
  exact MatrixBernstein.norm_tail_le_of_lieb_and_individual_mgf
    hn X μ hσ hK ht h_square_integrable hX_symmetric htrace_int htrace_int_neg
    (by simpa [l] using hindividual_pos)
    (by simpa [Xneg, l] using hindividual_pos_neg)
    hlieb_recursion hlieb_recursion_neg
    (by simpa [l] using hindividual_mgf_bound)
    (by simpa [Xneg, l] using hindividual_mgf_bound_neg)

/--
For centered, integrable, almost-everywhere Hermitian summands with integrable squares,
a uniform almost-everywhere norm bound, and positive variance proxy, the Bernstein
norm-tail bound follows from the Lieb trace recursion bounds for both signs at the
optimizing parameter. The summand hypotheses supply the scalar envelope and exponential
integrability.
-/
theorem MatrixBernstein.norm_tail_le_of_lieb
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ X
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ (fun i ω => -X i ω)
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)))) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have htrace_int : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum X ω))) μ := by
    exact
      MatrixBernstein.integrable_trace_exp
        (X := X) (K := K)
        (l := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)
        h_integrable hX_symmetric h_norm_bound
  have h_integrable_neg : ∀ i, Integrable (Xneg i) μ := by
    intro i
    simpa [Xneg] using (h_integrable i).neg
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have h_norm_bound_neg : ∀ i, ∀ᵐ ω ∂μ, ‖Xneg i ω‖ ≤ K := by
    intro i
    exact (h_norm_bound i).mono fun _ hω => by simpa [Xneg] using hω
  have h_exp_int :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                X i ω)) μ := by
    intro i
    exact matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
      (X := X) (K := K)
      (l := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)
      i (h_integrable i) (h_norm_bound i)
  have h_exp_int_neg :
      ∀ i,
        Integrable
          (fun ω =>
            NormedSpace.exp
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
                (-X i ω))) μ := by
    intro i
    have htmp :
        Integrable
          (fun ω => NormedSpace.exp (l • Xneg i ω)) μ :=
      matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
        (X := Xneg) (K := K) (l := l) i
        (h_integrable_neg i) (h_norm_bound_neg i)
    simpa [Xneg, l] using htmp
  have htrace_int_neg : Integrable
      (fun ω =>
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t •
              matrixBernsteinSum (fun i ω => -X i ω) ω))) μ := by
    have htmp :
        Integrable
          (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum Xneg ω))) μ :=
      MatrixBernstein.integrable_trace_exp
        (X := Xneg) (K := K) (l := l)
        h_integrable_neg hXneg_symmetric h_norm_bound_neg
    simpa [Xneg, l] using htmp
  exact
    MatrixBernstein.norm_tail_le_of_lieb_and_scalar_envelope
      hn X μ hσ hK ht h_integrable h_square_integrable h_mean_zero hX_symmetric
      h_norm_bound htrace_int htrace_int_neg h_exp_int h_exp_int_neg hlieb_recursion
      hlieb_recursion_neg
      (fun x hx =>
        matrixBernstein_scalar_mgfRate_envelope
          (K := K)
          (l := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)
          (matrixBernsteinMgfRate_den_optimizingLambda_pos
            (σ_sq := matrixBernsteinVarianceProxy μ X) hσ hK ht)
          hx)

/--
For a positive number of centered, integrable, almost-everywhere Hermitian summands
with integrable squares and positive variance proxy, a uniform almost-everywhere norm
bound and the two signed Lieb trace recursion bounds at the optimizing parameter give
the Bernstein norm-tail bound. The almost-everywhere norm bound implies `0 ≤ K`.
-/
theorem MatrixBernstein.norm_tail_le_of_lieb_of_pos_card
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (ht : 0 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hlieb_recursion :
      matrixBernsteinTraceMgf μ X
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ X
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t))))
    (hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ (fun i ω => -X i ω)
          (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t) ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum μ (fun i ω => -X i ω)
              (matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t)))) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let i0 : Fin N := ⟨0, by simpa using hN⟩
  have hK : 0 ≤ K :=
    matrixBernstein_norm_bound_nonneg_of_index i0 (h_norm_bound i0)
  exact MatrixBernstein.norm_tail_le_of_lieb
    hn X μ hσ hK ht h_integrable h_square_integrable h_mean_zero hX_symmetric
    h_norm_bound hlieb_recursion hlieb_recursion_neg

/-- The two-sided Bernstein bound for a nonempty independent family with positive
variance, centered and almost surely Hermitian summands, integrable summands and
squares, and a uniform almost-sure norm bound. At every nonnegative threshold,
independence supplies the two Lieb trace estimates for the family and its negative. -/
theorem matrixBernstein_norm_tail_le_of_pos_variance
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (hσ : 0 < matrixBernsteinVarianceProxy μ X) (ht : 0 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  let l : ℝ := matrixBernsteinOptimizingLambda (matrixBernsteinVarianceProxy μ X) K t
  let Xneg : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have h_independent_neg : MatrixBernsteinIndependent Xneg μ :=
    h_independent.neg
  have h_integrable_neg : ∀ i, Integrable (Xneg i) μ := by
    intro i
    simpa [Xneg] using (h_integrable i).neg
  have hXneg_symmetric : ∀ i, ∀ᵐ ω ∂μ, (Xneg i ω).IsHermitian := by
    intro i
    exact (hX_symmetric i).mono fun _ hω => hω.neg
  have h_norm_bound_neg : ∀ i, ∀ᵐ ω ∂μ, ‖Xneg i ω‖ ≤ K := by
    intro i
    exact (h_norm_bound i).mono fun _ hω => by simpa [Xneg] using hω
  have htrace_int :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ :=
    MatrixBernstein.integrable_trace_exp
      (X := X) (K := K) (l := l) h_integrable hX_symmetric h_norm_bound
  have htrace_int_neg :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum Xneg ω))) μ :=
    MatrixBernstein.integrable_trace_exp
      (X := Xneg) (K := K) (l := l)
      h_integrable_neg hXneg_symmetric h_norm_bound_neg
  have hlieb_recursion :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)) :=
    matrixBernstein_lieb_recursion_of_independent
      μ X h_independent h_integrable hX_symmetric h_norm_bound htrace_int
  have hlieb_recursion_neg :
      matrixBernsteinTraceMgf μ Xneg l ≤
        Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ Xneg l)) :=
    matrixBernstein_lieb_recursion_of_independent
      μ Xneg h_independent_neg h_integrable_neg hXneg_symmetric h_norm_bound_neg
      htrace_int_neg
  exact
    MatrixBernstein.norm_tail_le_of_lieb_of_pos_card
      hn hN X μ hσ ht h_integrable h_square_integrable h_mean_zero hX_symmetric
      h_norm_bound
      (by simpa [l] using hlieb_recursion)
      (by simpa [Xneg, l] using hlieb_recursion_neg)

/-- Zero variance forces every Hermitian summand to vanish almost surely. -/
lemma matrixBernstein_ae_eq_zero_of_varianceProxy_eq_zero
    {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hσ : matrixBernsteinVarianceProxy μ X = 0) :
    ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := by
  have hV_zero : matrixBernsteinVarianceMatrix μ X = 0 := by
    apply norm_eq_zero.mp
    simpa [matrixBernsteinVarianceProxy] using hσ
  have htrace_int :
      ∀ i, Integrable (fun ω => Matrix.trace ((X i ω) ^ 2)) μ := by
    intro i
    have hcomp :
        Integrable
          (fun ω =>
            Matrix.traceRightMulContinuousLinearMap
              (1 : Matrix (Fin n) (Fin n) ℝ) ((X i ω) ^ 2)) μ :=
      (Matrix.traceRightMulContinuousLinearMap
        (1 : Matrix (Fin n) (Fin n) ℝ)).integrable_comp (h_square_integrable i)
    simpa [Matrix.traceRightMulContinuousLinearMap_apply] using hcomp
  have htrace_integral :
      ∀ i,
        Matrix.trace (∫ ω, (X i ω) ^ 2 ∂μ) =
          ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
    intro i
    calc
      Matrix.trace (∫ ω, (X i ω) ^ 2 ∂μ) =
          Matrix.traceRightMulContinuousLinearMap
            (1 : Matrix (Fin n) (Fin n) ℝ) (∫ ω, (X i ω) ^ 2 ∂μ) := by
            simp [Matrix.traceRightMulContinuousLinearMap_apply]
      _ =
          ∫ ω,
            Matrix.traceRightMulContinuousLinearMap
              (1 : Matrix (Fin n) (Fin n) ℝ) ((X i ω) ^ 2) ∂μ := by
            exact (ContinuousLinearMap.integral_comp_comm
              (Matrix.traceRightMulContinuousLinearMap
                (1 : Matrix (Fin n) (Fin n) ℝ)) (h_square_integrable i)).symm
      _ = ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
            simp [Matrix.traceRightMulContinuousLinearMap_apply]
  have htrace_nonneg :
      ∀ i, 0 ≤ᵐ[μ] fun ω => Matrix.trace ((X i ω) ^ 2) := by
    intro i
    filter_upwards [hX_symmetric i] with ω hω
    have hsymm : (X i ω).IsSymm := by
      simpa using hω
    have hpsd : ((X i ω) ^ 2).PosSemidef := by
      simpa [pow_two, hsymm.eq] using Matrix.posSemidef_self_mul_conjTranspose (X i ω)
    exact hpsd.trace_nonneg
  have htraceV_sum :
      Matrix.trace (matrixBernsteinVarianceMatrix μ X) =
        ∑ i : Fin N, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
    calc
      Matrix.trace (matrixBernsteinVarianceMatrix μ X) =
          ∑ i : Fin N, Matrix.trace (∫ ω, (X i ω) ^ 2 ∂μ) := by
            simp [matrixBernsteinVarianceMatrix]
      _ = ∑ i : Fin N, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ := by
            exact Finset.sum_congr rfl fun i _ => htrace_integral i
  have hscalar_sum_zero :
      (∑ i : Fin N, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ) = 0 := by
    rw [← htraceV_sum, hV_zero]
    simp
  have hscalar_integral_zero :
      ∀ i, ∫ ω, Matrix.trace ((X i ω) ^ 2) ∂μ = 0 := by
    intro i
    exact
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => integral_nonneg_of_ae (htrace_nonneg j))).1
        hscalar_sum_zero i (Finset.mem_univ i)
  intro i
  have htrace_ae_zero :
      (fun ω => Matrix.trace ((X i ω) ^ 2)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (htrace_nonneg i) (htrace_int i)).1
      (hscalar_integral_zero i)
  filter_upwards [hX_symmetric i, htrace_ae_zero] with ω hω htr
  have hsymm : (X i ω).IsSymm := by
    simpa using hω
  have htr_mul :
      Matrix.trace ((X i ω) * (X i ω).conjTranspose) = 0 := by
    simpa [pow_two, hsymm.eq] using htr
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr_mul

/-- Zero variance forces the matrix Bernstein sum to vanish almost surely. -/
lemma matrixBernsteinSum_ae_eq_zero_of_varianceProxy_eq_zero
    {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hσ : matrixBernsteinVarianceProxy μ X = 0) :
    ∀ᵐ ω ∂μ, matrixBernsteinSum X ω = 0 := by
  have hX_zero :
      ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 :=
    matrixBernstein_ae_eq_zero_of_varianceProxy_eq_zero
      X μ h_square_integrable hX_symmetric hσ
  filter_upwards [Filter.eventually_all.mpr hX_zero] with ω hω
  simp [matrixBernsteinSum, hω]

/-- The two-sided Bernstein bound at zero variance for almost surely Hermitian summands
with integrable squares and a nonnegative threshold. -/
theorem matrixBernstein_norm_tail_le_of_zero_variance
    {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ}
    (hσ : matrixBernsteinVarianceProxy μ X = 0) (ht : 0 ≤ t)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t := by
  have hsum_zero :
      ∀ᵐ ω ∂μ, matrixBernsteinSum X ω = 0 :=
    matrixBernsteinSum_ae_eq_zero_of_varianceProxy_eq_zero
      X μ h_square_integrable hX_symmetric hσ
  by_cases htzero : t = 0
  · subst t
    have hprob_le_one :
        (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ (0 : ℝ)}).toReal ≤ 1 := by
      have hmeasure :
          μ {ω | ‖matrixBernsteinSum X ω‖ ≥ (0 : ℝ)} ≤ μ Set.univ :=
        measure_mono (Set.subset_univ _)
      have hreal :=
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) hmeasure
      simp [IsProbabilityMeasure.measure_univ] at hreal ⊢
    have htail_ge_one :
        1 ≤ matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K 0 := by
      have hn_one : (1 : ℝ) ≤ n := by
        exact_mod_cast Nat.succ_le_of_lt hn
      rw [hσ, matrixBernsteinTailBound]
      simp
      nlinarith
    exact hprob_le_one.trans htail_ge_one
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htzero)
    have hnot_event :
        ∀ᵐ ω ∂μ, ω ∉ {ω | ‖matrixBernsteinSum X ω‖ ≥ t} := by
      filter_upwards [hsum_zero] with ω hω
      simp [hω, not_le.mpr htpos]
    have hmeasure_zero : μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t} = 0 :=
      (measure_eq_zero_iff_ae_notMem).2 hnot_event
    rw [hmeasure_zero]
    simpa using matrixBernsteinTailBound_nonneg n (matrixBernsteinVarianceProxy μ X) K t

/-! ## Matrix Bernstein inequality -/

/-- The matrix Bernstein proposition for independent, centered real symmetric random
matrices of positive dimension. Under a probability measure, the matrices and their
squares are integrable, with a common almost-sure operator norm bound `K`.
Writing `σ² = ‖∑ᵢ E Xᵢ²‖`, for every `t ≥ 0` the probability of
`‖∑ᵢ Xᵢ‖ ≥ t` is at most `2n exp(-(t²/2)/(σ² + Kt/3))`. -/
def matrix_bernstein_inequality_hdp {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℝ) : Prop :=
  0 < n →
    MatrixBernsteinIndependent X μ →
      (∀ i, Integrable (X i) μ) →
        (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) →
          (∀ i, ∫ ω, X i ω ∂μ = 0) →
            (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) →
              (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) →
                ∀ t : ℝ, 0 ≤ t →
                  (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
                    matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t

/-- The matrix Bernstein inequality for an empty family holds for every real `K`. -/
theorem matrix_bernstein_inequality_hdp_of_no_summands {n : ℕ}
    (X : Fin 0 → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℝ) :
    matrix_bernstein_inequality_hdp X μ K := by
  intro hn _hindep _h_integrable _h_square_integrable _h_mean_zero _h_symmetric
    _h_norm_bound t ht
  have hsum_zero : ∀ ω, matrixBernsteinSum X ω = 0 := by
    intro ω
    simp [matrixBernsteinSum]
  have hvar_zero : matrixBernsteinVarianceProxy μ X = 0 := by
    simp [matrixBernsteinVarianceProxy, matrixBernsteinVarianceMatrix]
  by_cases htzero : t = 0
  · subst t
    have hprob_le_one :
        (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ (0 : ℝ)}).toReal ≤ 1 := by
      have hmeasure :
          μ {ω | ‖matrixBernsteinSum X ω‖ ≥ (0 : ℝ)} ≤ μ Set.univ :=
        measure_mono (Set.subset_univ _)
      have hreal :=
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) hmeasure
      simp [IsProbabilityMeasure.measure_univ] at hreal ⊢
    have htail_ge_one :
        1 ≤ matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K 0 := by
      have hn_one : (1 : ℝ) ≤ n := by
        exact_mod_cast Nat.succ_le_of_lt hn
      rw [hvar_zero, matrixBernsteinTailBound]
      simp
      nlinarith
    exact hprob_le_one.trans htail_ge_one
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm htzero)
    have hset_empty : {ω | ‖matrixBernsteinSum X ω‖ ≥ t} = ∅ := by
      ext ω
      simp [hsum_zero ω, not_le.mpr htpos]
    rw [hset_empty]
    simpa using matrixBernsteinTailBound_nonneg n (matrixBernsteinVarianceProxy μ X) K t

/-- The two-sided matrix Bernstein inequality holds for every finite family satisfying
the independence, centering, integrability, symmetry, and norm-bound premises.
This includes the empty family and zero variance. -/
theorem matrix_bernstein_inequality_hdp_all {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℝ) :
    matrix_bernstein_inequality_hdp X μ K := by
  cases N with
  | zero =>
      exact matrix_bernstein_inequality_hdp_of_no_summands X μ K
  | succ N =>
      intro hn hindep h_integrable h_square_integrable h_mean_zero h_symmetric
        h_norm_bound t ht
      by_cases hσpos : 0 < matrixBernsteinVarianceProxy μ X
      · exact matrixBernstein_norm_tail_le_of_pos_variance
          (N := N + 1) hn (Nat.succ_pos N) X μ hindep hσpos ht h_integrable
          h_square_integrable h_mean_zero h_symmetric h_norm_bound
      · have hσzero : matrixBernsteinVarianceProxy μ X = 0 := by
          exact le_antisymm (le_of_not_gt hσpos) (matrixBernsteinVarianceProxy_nonneg μ X)
        exact matrixBernstein_norm_tail_le_of_zero_variance
          hn X μ hσzero ht h_square_integrable h_symmetric

end RMT
