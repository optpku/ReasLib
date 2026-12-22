/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.CentralLimit.VarianceWeightedRow
public import Mathlib.Probability.Distributions.Gaussian.Real
import ReasLib.Probability.CentralLimit.CharacteristicKernel
import ReasLib.Probability.RandomVariableArray.CharacteristicFunction
import ReasLib.MeasureTheory.Measure.DiracConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The Lindeberg–Feller central limit theorem

For a triangular array of rowwise independent centered real random variables
with total variance one in each row, the Lindeberg condition is equivalent to
asymptotic negligibility of the entries and weak convergence of the row-sum
laws to the standard Gaussian. The proof analyzes characteristic functions
using the variance-weighted row laws. Under the Lindeberg condition, the
principal logarithm of the row-sum characteristic function is asymptotic,
at each fixed frequency, to the sum of the entry characteristic functions
minus one per entry, in the sense that the difference tends to zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω]

namespace RealRandomVariableArray

section

/-- Each tail probability in a fixed row is controlled by the matching
truncated second moment via the elementary bound `1 ≤ ε⁻¹^2 * x^2` on the tail event
`{ω | ε < |A n i ω|}`. -/
private lemma tailProbLeScaledTruncatedSecondMoment
    (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] [A.IsNormed μ]
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (i : Fin (A.rowLength n)) :
    μ {ω | ε < |A n i ω|} ≤
      ENNReal.ofReal
        (ε⁻¹ ^ (2 : ℕ) *
          ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ) := by
  let s : Set Ω := {ω | ε < |A n i ω|}
  have hs : MeasurableSet s := by
    -- Proof comment: the tail event is measurable because each array entry is measurable.
    exact measurableSet_lt measurable_const
      ((continuous_abs : Continuous (fun x : ℝ ↦ |x|)).measurable.comp
        (A.measurable_entry n i))
  have hsqInt : Integrable (fun ω ↦ (A n i ω) ^ (2 : ℕ)) μ := by
    simpa using
      (RealRandomVariableArray.IsNormed.memLp_two (A := A) (μ := μ) n i).integrable_sq
  have hLeftInt : Integrable (Set.indicator s (fun _ : Ω ↦ (1 : ℝ))) μ := by
    exact (integrable_const (1 : ℝ)).indicator hs
  have hRightInt :
      Integrable (Set.indicator s (fun ω ↦ ε⁻¹ ^ (2 : ℕ) * (A n i ω) ^ (2 : ℕ))) μ := by
    exact (hsqInt.const_mul (ε⁻¹ ^ (2 : ℕ))).indicator hs
  have hPointwise :
      ∀ᵐ ω ∂μ,
        Set.indicator s (fun _ : Ω ↦ (1 : ℝ)) ω ≤
          Set.indicator s (fun ω ↦ ε⁻¹ ^ (2 : ℕ) * (A n i ω) ^ (2 : ℕ)) ω := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases hω : ω ∈ s
    · have hTail : ε < |A n i ω| := hω
      have hsq_abs : ε ^ (2 : ℕ) < |A n i ω| ^ (2 : ℕ) := by
        nlinarith [hε, abs_nonneg (A n i ω), hTail]
      have hsq : ε ^ (2 : ℕ) < (A n i ω) ^ (2 : ℕ) := by
        simpa [sq_abs] using hsq_abs
      have hone : (1 : ℝ) ≤ (ε ^ (2 : ℕ))⁻¹ * (A n i ω) ^ (2 : ℕ) := by
        have hεsq : 0 < ε ^ (2 : ℕ) := by positivity
        have hdiv : (1 : ℝ) < (A n i ω) ^ (2 : ℕ) / (ε ^ (2 : ℕ)) := by
          exact (one_lt_div hεsq).2 hsq
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv.le
      simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (show Set.indicator s (fun _ : Ω ↦ (1 : ℝ)) ω ≤
            Set.indicator s (fun ω ↦ ε⁻¹ ^ (2 : ℕ) * (A n i ω) ^ (2 : ℕ)) ω by
          simp [s, hω, hone])
    · simp [s, hω]
  have hMono :
      ∫ ω, Set.indicator s (fun _ : Ω ↦ (1 : ℝ)) ω ∂μ ≤
        ∫ ω, Set.indicator s (fun ω ↦ ε⁻¹ ^ (2 : ℕ) * (A n i ω) ^ (2 : ℕ)) ω ∂μ := by
    exact integral_mono_ae hLeftInt hRightInt hPointwise
  have hRightEq :
      ∫ ω, Set.indicator s (fun ω ↦ ε⁻¹ ^ (2 : ℕ) * (A n i ω) ^ (2 : ℕ)) ω ∂μ =
        ε⁻¹ ^ (2 : ℕ) *
          ∫ ω, Set.indicator s (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂μ := by
    have hRewrite :
        Set.indicator s (fun ω ↦ ε⁻¹ ^ (2 : ℕ) * (A n i ω) ^ (2 : ℕ)) =
          fun ω ↦ ε⁻¹ ^ (2 : ℕ) * Set.indicator s (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [hRewrite, integral_const_mul]
  have hTruncNonneg :
      0 ≤ ∫ ω, Set.indicator s (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂μ := by
    exact integral_nonneg fun ω ↦ by
      by_cases hω : ω ∈ s <;> simp [hω, sq_nonneg]
  have hScaledNonneg :
      0 ≤ ε⁻¹ ^ (2 : ℕ) *
        ∫ ω, Set.indicator s (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂μ := by
    positivity
  have hToReal :
      μ.real s ≤
        ε⁻¹ ^ (2 : ℕ) *
          ∫ ω, Set.indicator s (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂μ := by
    calc
      μ.real s = ∫ ω, Set.indicator s (fun _ : Ω ↦ (1 : ℝ)) ω ∂μ := by
        symm
        exact MeasureTheory.integral_indicator_one (μ := μ) (s := s) hs
      _ ≤ ∫ ω, Set.indicator s (fun ω ↦ ε⁻¹ ^ (2 : ℕ) * (A n i ω) ^ (2 : ℕ)) ω ∂μ := hMono
      _ = ε⁻¹ ^ (2 : ℕ) *
            ∫ ω, Set.indicator s (fun ω ↦ (A n i ω) ^ (2 : ℕ)) ω ∂μ := hRightEq
  refine ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ s) hScaledNonneg |>.2 ?_
  exact hToReal

/-- A rowwise independent, normed real random-variable array under a probability measure is null
if it satisfies the Lindeberg condition. The condition supplies centering, and its
truncated second moments force the rowwise supremum of the tail probabilities to tend to zero
at each positive threshold. -/
theorem isNull_of_satisfiesLindebergCondition
    (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    [A.IsIndependent μ] [A.IsNormed μ]
    (hLindeberg : A.SatisfiesLindebergCondition μ) :
    A.IsNull μ := by
  refine
    { toIsCentered := hLindeberg.toIsCentered
      asymptotically_negligible := ?_ }
  intro ε hε
  let c : ℝ := ε⁻¹ ^ (2 : ℕ)
  have hTrunc :=
    (satisfiesLindebergCondition_iff A μ (hCentered := hLindeberg.toIsCentered)).1 hLindeberg hε
  have hBound :
      ∀ n, (⨆ i : Fin (A.rowLength n), μ {ω | ε < |A n i ω|}) ≤
        ENNReal.ofReal
          (c *
            ∑ i : Fin (A.rowLength n),
              ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ) := by
    intro n
    refine iSup_le fun i ↦ ?_
    have hTail :=
      tailProbLeScaledTruncatedSecondMoment (A := A) (μ := μ) hε n i
    have hNonnegTerm :
        ∀ j : Fin (A.rowLength n), 0 ≤
          ∫ ω, Set.indicator {ω | ε < |A n j ω|} (fun ω ↦ (A n j ω) ^ 2) ω ∂μ := by
      intro j
      exact integral_nonneg fun ω ↦ by
        by_cases hω : ε < |A n j ω| <;> simp [hω, sq_nonneg]
    have hTermLe :
        ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ ≤
          ∑ j : Fin (A.rowLength n),
            ∫ ω, Set.indicator {ω | ε < |A n j ω|} (fun ω ↦ (A n j ω) ^ 2) ω ∂μ := by
      exact Finset.single_le_sum (fun j _ ↦ hNonnegTerm j) (Finset.mem_univ i)
    have hScaledLe :
        c *
            ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ ≤
          c *
            ∑ j : Fin (A.rowLength n),
              ∫ ω, Set.indicator {ω | ε < |A n j ω|} (fun ω ↦ (A n j ω) ^ 2) ω ∂μ := by
      have hc_nonneg : 0 ≤ c := by
        dsimp [c]
        positivity
      gcongr
    exact hTail.trans (ENNReal.ofReal_le_ofReal hScaledLe)
  have hUpperReal :
      Tendsto
        (fun n ↦
          c *
            ∑ i : Fin (A.rowLength n),
              ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ)
        atTop (𝓝 0) := by
    simpa [c] using (tendsto_const_nhds.mul hTrunc)
  have hUpper :
      Tendsto
        (fun n ↦
          ENNReal.ofReal
            (c *
              ∑ i : Fin (A.rowLength n),
                ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ))
        atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hUpperReal
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hUpper
      (fun n ↦ bot_le)
      hBound

variable (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
variable [A.IsIndependent μ] [hCentered : A.IsCentered μ] [A.IsNormed μ]

omit hCentered [A.IsNormed μ] in
/-- The characteristic function of a row sum factors into the product of
the entry characteristic functions in that row. -/
private lemma rowSumLaw_charFun_eq_prod_entryCharFun
    (n : ℕ) (t : ℝ) :
    charFun (A.rowSumLaw μ n : Measure ℝ) t =
      ∏ i : Fin (A.rowLength n), charFun (μ.map (A n i)) t := by
  -- Proof comment: rewrite the row-sum law as the pushforward of the actual row sum, then apply
  -- the finite-family characteristic-function factorization from rowwise independence.
  rw [A.rowSumLaw_toMeasure μ n]
  have hrow : A.rowSum n = fun ω ↦ ∑ i : Fin (A.rowLength n), A n i ω := by
    funext ω
    simp [RealRandomVariableArray.rowSum, Finset.sum_apply]
  rw [hrow]
  simpa using congrFun
    ((RealRandomVariableArray.IsIndependent.rowwise (A := A) (μ := μ) n).charFun_map_fun_sum_eq_prod
      (fun i ↦ (A.measurable_entry n i).aemeasurable)) t

omit [A.IsIndependent μ] hCentered [A.IsNormed μ] in
/-- Weak convergence of the row-sum laws to `𝒩(0,1)` yields the
expected pointwise characteristic-function limit. -/
private lemma rowSumLaw_charFun_tendsto_gaussian
    (hGaussian :
      Tendsto (A.rowSumLaw μ) atTop
        (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))))
    (t : ℝ) :
    Tendsto
      (fun n ↦ charFun (A.rowSumLaw μ n : Measure ℝ) t)
      atTop
      (𝓝 (Complex.exp (-(t ^ 2 / 2 : ℝ)))) := by
  -- Proof comment: this is the direct characteristic-function consequence of weak convergence.
  simpa [ProbabilityTheory.charFun_gaussianReal, neg_div] using
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hGaussian t)

omit [IsProbabilityMeasure μ] [A.IsIndependent μ] hCentered [A.IsNormed μ] in
/-- Rewrite the weighted-entry kernel integral as a source-variable
integral against `μ`, with the quadratic weight moved into the integrand. -/
private lemma integral_centeredKernel_weightedEntry
    (n : ℕ) (i : Fin (A.rowLength n)) (t : ℝ) :
    ∫ x, centeredQuadraticCharFunKernelBCF t x
      ∂(((μ.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)).map (A n i)) : Measure ℝ) =
        ∫ ω, centeredQuadraticCharFunKernel t (A n i ω) * (((A n i ω : ℂ) ^ (2 : ℕ))) ∂μ := by
  have hKernelMap :
      AEStronglyMeasurable (centeredQuadraticCharFunKernelBCF t : ℝ → ℂ)
        (Measure.map (A n i) (μ.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2))) := by
    exact
      (centeredQuadraticCharFunKernelBCF t).continuous.stronglyMeasurable.aestronglyMeasurable
  have hDensityMeas :
      Measurable (fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)) := by
    exact ((A.measurable_entry n i).pow_const 2).ennreal_ofReal
  have hDensityFinite :
      ∀ᵐ ω ∂μ, ENNReal.ofReal ((A n i ω) ^ 2) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ by simp
  -- Proof comment: first remove the pushforward, then rewrite the `withDensity` integral as a
  -- source integral with the quadratic weight moved into the integrand.
  rw [integral_map (A.measurable_entry n i).aemeasurable hKernelMap]
  rw [integral_withDensity_eq_integral_toReal_smul hDensityMeas hDensityFinite]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [coe_centeredQuadraticCharFunKernelBCF]
  change
    (((ENNReal.ofReal ((A n i ω) ^ 2)).toReal : ℝ) • centeredQuadraticCharFunKernel t (A n i ω)) =
      centeredQuadraticCharFunKernel t (A n i ω) * (((A n i ω : ℂ) ^ (2 : ℕ)))
  rw [ENNReal.toReal_ofReal (sq_nonneg (A n i ω)), Complex.real_smul]
  simp [pow_two, mul_comm]

omit [A.IsIndependent μ] [A.IsNormed μ] in
/-- One weighted entry law integrates the centered quadratic kernel to
the corresponding characteristic-function increment `φₙ,ᵢ(t) - 1`. -/
private lemma integral_centeredKernel_eq_entryCharFun_sub_one
    (n : ℕ) (i : Fin (A.rowLength n)) (t : ℝ) :
    ∫ x, centeredQuadraticCharFunKernelBCF t x
      ∂(((μ.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)).map (A n i)) : Measure ℝ) =
        charFun (μ.map (A n i)) t - 1 := by
  have hTransport :=
    integral_centeredKernel_weightedEntry
      (A := A) (μ := μ) n i t
  have hEntryInt :
      Integrable (fun ω ↦ (A n i ω : ℂ)) μ :=
    (RealRandomVariableArray.IsCentered.integrable (A := A) (μ := μ) n i).ofReal
  have hLinearInt :
      Integrable (fun ω ↦ Complex.I * (t * A n i ω : ℝ)) μ := by
    have hConst :
        Integrable (fun ω ↦ (Complex.I * (t : ℂ)) * (A n i ω : ℂ)) μ :=
      hEntryInt.const_mul (Complex.I * (t : ℂ))
    simpa [mul_assoc, mul_left_comm, mul_comm] using hConst
  have hExpKernelMeas :
      Measurable (fun ω ↦ Complex.exp (t * A n i ω * Complex.I)) := by
    refine Complex.measurable_exp.comp ?_
    simpa using
      (Complex.measurable_ofReal.comp ((A.measurable_entry n i).const_mul t)).mul_const Complex.I
  have hExpKernelInt :
      Integrable (fun ω ↦ Complex.exp (t * A n i ω * Complex.I)) μ := by
    refine Integrable.of_bound hExpKernelMeas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_exp_ofReal_mul_I (t * A n i ω)).le
  have hExpSubOneInt :
      Integrable (fun ω ↦ Complex.exp (t * A n i ω * Complex.I) - 1) μ :=
    hExpKernelInt.sub (integrable_const 1)
  have hMeanZero :
      ∫ ω, Complex.I * (t * A n i ω : ℝ) ∂μ = 0 := by
    have hOfReal :
        ∫ ω, (A n i ω : ℂ) ∂μ = ((∫ ω, A n i ω ∂μ : ℝ) : ℂ) := by
      exact integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun ω ↦ A n i ω)
    -- Proof comment: convert the complex linear term into a scalar multiple of the centered entry
    -- expectation and then use the centeredness hypothesis.
    calc
      ∫ ω, Complex.I * (t * A n i ω : ℝ) ∂μ =
          ∫ ω, (Complex.I * (t : ℂ)) * (A n i ω : ℂ) ∂μ := by
            congr with ω
            simp [mul_assoc]
      _ = (Complex.I * (t : ℂ)) * ∫ ω, (A n i ω : ℂ) ∂μ := by
            simpa using
              (integral_const_mul (μ := μ) (Complex.I * (t : ℂ))
                (fun ω ↦ (A n i ω : ℂ)))
      _ = (Complex.I * (t : ℂ)) * ((∫ ω, A n i ω ∂μ : ℝ) : ℂ) := by
            rw [hOfReal]
      _ = 0 := by
            simp [RealRandomVariableArray.IsCentered.expectation_eq_zero
              (A := A) (μ := μ) n i]
  have hKernelMap :
      AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I))
        (Measure.map (A n i) μ) := by
    refine (Complex.measurable_exp.comp ?_).aestronglyMeasurable
    simpa using
      (Complex.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul_const Complex.I
  -- after the transport lemma, remove the denominator pointwise with
  -- `centeredQuadraticCharFunKernel_mul_sq` and only then identify the remaining source integral
  -- with `φₙ,ᵢ(t) - 1`.
  calc
    ∫ x, centeredQuadraticCharFunKernelBCF t x
        ∂(((μ.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)).map (A n i)) : Measure ℝ) =
        ∫ ω, centeredQuadraticCharFunKernel t (A n i ω) * (((A n i ω : ℂ) ^ (2 : ℕ))) ∂μ :=
          hTransport
    _ = ∫ ω,
          (Complex.exp (t * A n i ω * Complex.I) - 1 - Complex.I * (t * A n i ω : ℝ)) ∂μ := by
          refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
          simpa using centeredQuadraticCharFunKernel_mul_sq (t := t) (x := A n i ω)
    _ = ∫ ω, (Complex.exp (t * A n i ω * Complex.I) - 1) ∂μ := by
          rw [integral_sub hExpSubOneInt hLinearInt, hMeanZero, sub_zero]
    _ = ∫ ω, Complex.exp (t * A n i ω * Complex.I) ∂μ - 1 := by
          symm
          rw [integral_sub hExpKernelInt (integrable_const 1)]
          simp
    _ = charFun (μ.map (A n i)) t - 1 := by
          rw [MeasureTheory.charFun_apply_real]
          rw [integral_map (A.measurable_entry n i).aemeasurable hKernelMap]

/-- The row sum `∑ (φₙ,ᵢ(t) - 1)` equals the kernel integral
against the variance-weighted row law. -/
private lemma sum_entryCharFun_sub_one_eq_weightedIntegral
    (n : ℕ) (t : ℝ) :
    ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1) =
      ∫ x, centeredQuadraticCharFunKernelBCF t x ∂(A.varianceWeightedRowLaw μ n : Measure ℝ) := by
  calc
    ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1) =
        ∑ i : Fin (A.rowLength n),
          ∫ x, centeredQuadraticCharFunKernelBCF t x
            ∂(((μ.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)).map (A n i)) : Measure ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          symm
          exact
            integral_centeredKernel_eq_entryCharFun_sub_one
              (A := A) (μ := μ) n i t
    _ = ∫ x, centeredQuadraticCharFunKernelBCF t x ∂(A.varianceWeightedRowLaw μ n : Measure ℝ) := by
          rw [varianceWeightedRowLaw_toMeasure, varianceWeightedRowMeasure]
          symm
          refine integral_finsetSum_measure ?_
          intro i hi
          have hSqInt : HasFiniteIntegral (fun ω ↦ (A n i ω) ^ 2) μ := by
            have hIntegrableSq : Integrable (fun ω ↦ (A n i ω) ^ 2) μ := by
              simpa using
                (RealRandomVariableArray.IsNormed.memLp_two (A := A) (μ := μ) n i).integrable_sq
            exact hIntegrableSq.hasFiniteIntegral
          let ν := μ.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)
          have hFinite : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hSqInt
          exact @BoundedContinuousFunction.integrable ℝ _ _ (ν.map (A n i)) ℂ _ _ _ _ _
            (@Measure.isFiniteMeasure_map Ω ℝ _ _ ν hFinite (A n i))
            (centeredQuadraticCharFunKernelBCF t)

/-- Convergence of the variance-weighted row laws to `δ₀` transports
to the characteristic-function limit `∑ (φₙ,ᵢ(t) - 1) → -t²/2`. -/
private lemma tendsto_entryCharFun_sub_one_sum_of_weightedLaw
    (t : ℝ)
    (hWeighted :
      Tendsto (fun n ↦ A.varianceWeightedRowLaw μ n) atTop (𝓝 (diracProba (0 : ℝ)))) :
    Tendsto
      (fun n ↦ ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1))
      atTop
      (𝓝 ((-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
  have hIntegral :
      Tendsto
        (fun n ↦ ∫ x, centeredQuadraticCharFunKernelBCF t x
          ∂(A.varianceWeightedRowLaw μ n : Measure ℝ))
        atTop
        (𝓝
          (∫ x, centeredQuadraticCharFunKernelBCF t x
            ∂((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ))) := by
    exact
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hWeighted
        (centeredQuadraticCharFunKernelBCF t)
  have hDirac :
      (∫ x, centeredQuadraticCharFunKernelBCF t x
        ∂((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ)) =
        ((-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ)) := by
    -- Proof comment: the Dirac limit evaluates the bounded continuous kernel at `0`.
    rw [show (((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ)) = Measure.dirac (0 : ℝ)
      by rfl]
    simp [centeredQuadraticCharFunKernel_apply_zero]
  have hIntegral' :
      Tendsto
        (fun n ↦ ∫ x, centeredQuadraticCharFunKernelBCF t x
          ∂(A.varianceWeightedRowLaw μ n : Measure ℝ))
        atTop
        (𝓝 ((-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
    convert hIntegral using 1
    exact congrArg nhds hDirac.symm
  have hEq :
      (fun n ↦ ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1)) =
        fun n ↦ ∫ x, centeredQuadraticCharFunKernelBCF t x
          ∂(A.varianceWeightedRowLaw μ n : Measure ℝ) := by
    funext n
    exact
      sum_entryCharFun_sub_one_eq_weightedIntegral
        (A := A) (μ := μ) n t
  -- Proof comment: combine the rowwise integral identity with the bounded-continuous transport of
  -- weak convergence to `δ₀`.
  rw [hEq]
  exact hIntegral'

omit [A.IsIndependent μ] hCentered [A.IsNormed μ] in
/-- For a fixed frequency `t`, a null array makes the entry
characteristic functions uniformly close to `1` across each row. -/
private lemma eventually_entryCharFunSubOne_le_of_isNull
    (hNull : A.IsNull μ)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ∀ i : Fin (A.rowLength n), ‖charFun (μ.map (A n i)) t - 1‖ ≤ δ := by
  let η : ℝ := δ / (4 * (|t| + 1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hTailSmall :
      ∀ᶠ n in atTop,
        ⨆ i : Fin (A.rowLength n), μ {ω | η < |A n i ω|} ≤ ENNReal.ofReal (δ / 4) := by
    -- Proof comment: use the null-array tail criterion at the cutoff `η`.
    have hTail := hNull.asymptotically_negligible hη
    exact hTail.eventually (Iic_mem_nhds <| by
      exact ENNReal.ofReal_pos.2 (by positivity : 0 < δ / 4))
  filter_upwards [hTailSmall] with n hnTail i
  let s : Set Ω := {ω | η < |A n i ω|}
  let f : Ω → ℂ := fun ω ↦ Complex.exp (t * A n i ω * Complex.I) - 1
  have hs : MeasurableSet s := by
    -- Proof comment: the tail event is measurable because the array entry is measurable.
    exact measurableSet_lt measurable_const (A.measurable_entry n i).norm
  have htail_real : μ.real s ≤ δ / 4 := by
    -- Proof comment: specialize the rowwise null-array supremum bound to the chosen entry.
    refine ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ δ / 4) ?_
    exact le_trans (le_iSup (fun j : Fin (A.rowLength n) ↦ μ {ω | η < |A n j ω|}) i) hnTail
  have hgood_const : |t| * η ≤ δ / 4 := by
    have ht_le : |t| ≤ |t| + 1 := by linarith
    calc
      |t| * η ≤ (|t| + 1) * η := by gcongr
      _ = δ / 4 := by
            dsimp [η]
            field_simp
  have hpoint_two : ∀ ω, ‖f ω‖ ≤ 2 := by
    intro ω
    have hnorm_exp : ‖Complex.exp (t * A n i ω * Complex.I)‖ = 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_exp_ofReal_mul_I (t * A n i ω))
    calc
      ‖f ω‖ = ‖Complex.exp (t * A n i ω * Complex.I) - 1‖ := by rfl
      _ ≤ ‖Complex.exp (t * A n i ω * Complex.I)‖ + ‖(1 : ℂ)‖ := by
            simpa using norm_sub_le (Complex.exp (t * A n i ω * Complex.I)) (1 : ℂ)
      _ = 2 := by
            rw [hnorm_exp]
            norm_num
  have hgood_point : ∀ ω ∈ sᶜ, ‖f ω‖ ≤ |t| * η := by
    intro ω hω
    have hω_le : |A n i ω| ≤ η := by
      exact le_of_not_gt <| by simpa [s] using hω
    calc
      ‖f ω‖ = ‖Complex.exp (t * A n i ω * Complex.I) - 1‖ := by rfl
      _ ≤ |t * A n i ω| := by
            simpa [mul_assoc, mul_left_comm, mul_comm, Real.norm_eq_abs] using
              (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * A n i ω))
      _ = |t| * |A n i ω| := by rw [abs_mul]
      _ ≤ |t| * η := by gcongr
  have htail_int : ‖∫ ω in s, f ω ∂μ‖ ≤ δ / 2 := by
    -- Proof comment: on the tail set the integrand is bounded by `2`, so its integral is
    -- controlled by the tail probability.
    calc
      ‖∫ ω in s, f ω ∂μ‖ ≤ 2 * μ.real s := by
        exact
          norm_setIntegral_le_of_norm_le_const
            (μ := μ) (s := s) (f := f) (by simp) fun ω _ ↦ hpoint_two ω
      _ ≤ 2 * (δ / 4) := by gcongr
      _ = δ / 2 := by ring
  have hgood_int : ‖∫ ω in sᶜ, f ω ∂μ‖ ≤ δ / 4 := by
    -- Proof comment: on the complement of the tail set, the small-entry estimate bounds the
    -- characteristic-function defect by `|t| * η`.
    calc
      ‖∫ ω in sᶜ, f ω ∂μ‖ ≤ (|t| * η) * μ.real sᶜ := by
        exact
          norm_setIntegral_le_of_norm_le_const
            (μ := μ) (s := sᶜ) (f := f) (by simp) hgood_point
      _ ≤ (|t| * η) * 1 := by
        gcongr
        exact measureReal_le_one
      _ = |t| * η := by ring
      _ ≤ δ / 4 := hgood_const
  have hexp_int : Integrable (fun ω ↦ Complex.exp (t * A n i ω * Complex.I)) μ := by
    have hmeas :
        Measurable (fun ω ↦ Complex.exp (t * A n i ω * Complex.I)) := by
      refine Complex.measurable_exp.comp ?_
      simpa using
        (Complex.measurable_ofReal.comp ((A.measurable_entry n i).const_mul t)).mul_const
          Complex.I
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall ?_
    intro ω
    have hnorm_exp : ‖Complex.exp (t * A n i ω * Complex.I)‖ = 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_exp_ofReal_mul_I (t * A n i ω))
    simp [hnorm_exp]
  have hf_int : Integrable f μ := by
    exact hexp_int.sub (integrable_const 1)
  have hchar_split :
      charFun (μ.map (A n i)) t - 1 = ∫ ω in s, f ω ∂μ + ∫ ω in sᶜ, f ω ∂μ := by
    have hconst : (∫ ω, (1 : ℂ) ∂μ) = 1 := by simp
    have hkernel_meas :
        AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I))
          (Measure.map (A n i) μ) := by
      refine (Complex.measurable_exp.comp ?_).aestronglyMeasurable
      simpa using
        (Complex.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul_const Complex.I
    -- Proof comment: rewrite the entry characteristic function as the integral of `f`, then split
    -- it into the tail and small-entry regions.
    rw [MeasureTheory.charFun_apply_real]
    rw [integral_map (A.measurable_entry n i).aemeasurable hkernel_meas]
    rw [← hconst, ← integral_sub hexp_int (integrable_const 1)]
    simpa [f] using (integral_add_compl hs hf_int).symm
  calc
    ‖charFun (μ.map (A n i)) t - 1‖ =
        ‖∫ ω in s, f ω ∂μ + ∫ ω in sᶜ, f ω ∂μ‖ := by
          rw [hchar_split]
    _ ≤ ‖∫ ω in s, f ω ∂μ‖ + ‖∫ ω in sᶜ, f ω ∂μ‖ := by
          exact norm_add_le _ _
    _ ≤ δ / 2 + δ / 4 := by
          gcongr
    _ ≤ δ := by
          linarith

omit [A.IsIndependent μ] hCentered [A.IsNormed μ] in
/-- For a fixed frequency `t`, the supremum of the norms of the characteristic-function
defects across each row of a null array tends to zero. -/
private lemma entryCharFunSubOneSup_tendstoZero_of_isNull
    (hNull : A.IsNull μ) (t : ℝ) :
    Tendsto
      (fun n ↦ ⨆ i : Fin (A.rowLength n), ‖charFun (μ.map (A n i)) t - 1‖)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hHalf : 0 < ε / 2 := by positivity
  filter_upwards [eventually_entryCharFunSubOne_le_of_isNull
    (A := A) (μ := μ) hNull t hHalf] with n hn
  let defect (i : Fin (A.rowLength n)) := ‖charFun (μ.map (A n i)) t - 1‖
  have hSup : 0 ≤ (⨆ i, defect i) ∧ (⨆ i, defect i) ≤ ε / 2 := by
    by_cases h : Nonempty (Fin (A.rowLength n))
    · refine ⟨?_, @ciSup_le ℝ _ _ h defect _ hn⟩
      obtain ⟨i⟩ := h
      exact (norm_nonneg _).trans (le_ciSup (Set.finite_range defect).bddAbove i)
    · rw [@iSup_of_empty' ℝ _ _ (not_nonempty_iff.mp h) defect, Real.sSup_empty]
      exact ⟨le_rfl, hHalf.le⟩
  obtain ⟨hsup_nonneg, hsup_le⟩ := hSup
  change dist (⨆ i, defect i) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  exact lt_of_le_of_lt hsup_le (by linarith)

omit [A.IsIndependent μ] in
/-- Under the null-array hypothesis, the first-order logarithmic
remainder `Σ log φₙ,i(t) - Σ (φₙ,i(t) - 1)` tends to `0` at each fixed frequency. -/
private lemma tendsto_sumLogEntryCharFun_sub_sumDefects
    (hNull : A.IsNull μ) (t : ℝ) :
    Tendsto
      (fun n ↦
        ‖(∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) t)) -
            ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1)‖)
      atTop
      (𝓝 0) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  let B : ℝ := t ^ (2 : ℕ) / 2 + 1
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * B))
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδbound : δ ≤ ε / (2 * B) := by
    dsimp [δ]
    exact min_le_right _ _
  filter_upwards [eventually_entryCharFunSubOne_le_of_isNull
    (A := A) (μ := μ) hNull t hδpos] with n hn
  let z : Fin (A.rowLength n) → ℂ := fun i ↦ charFun (μ.map (A n i)) t
  have hterm :
      ∀ i : Fin (A.rowLength n),
        ‖Complex.log (z i) - (z i - 1)‖ ≤ δ * ‖z i - 1‖ := by
    intro i
    have hz_lt_one : ‖z i - 1‖ < 1 := by
      have hquarter : (1 / 2 : ℝ) < 1 := by norm_num
      exact lt_of_le_of_lt (hn i) (lt_of_le_of_lt hδhalf hquarter)
    calc
      ‖Complex.log (z i) - (z i - 1)‖ =
          ‖Complex.log (1 + (z i - 1)) - (z i - 1)‖ := by
            congr 1
            ring
      _ ≤ ‖z i - 1‖ ^ (2 : ℕ) * (1 - ‖z i - 1‖)⁻¹ / 2 := by
            exact Complex.norm_log_one_add_sub_self_le hz_lt_one
      _ ≤ ‖z i - 1‖ ^ (2 : ℕ) := by
            have hhalf : ‖z i - 1‖ ≤ 1 / 2 := le_trans (hn i) hδhalf
            have hInv : (1 - ‖z i - 1‖)⁻¹ ≤ 2 := by
              have hge : (1 / 2 : ℝ) ≤ 1 - ‖z i - 1‖ := by linarith
              have htmp : 1 / (1 - ‖z i - 1‖) ≤ (1 / (1 / 2 : ℝ)) := by
                exact one_div_le_one_div_of_le (by norm_num : 0 < (1 / 2 : ℝ)) hge
              simpa using htmp
            nlinarith [norm_nonneg (z i - 1)]
      _ ≤ δ * ‖z i - 1‖ := by
            nlinarith [hn i, norm_nonneg (z i - 1)]
  have hsum :
      ∑ i : Fin (A.rowLength n), ‖Complex.log (z i) - (z i - 1)‖ ≤
        δ * ∑ i : Fin (A.rowLength n), ‖z i - 1‖ := by
    calc
      ∑ i : Fin (A.rowLength n), ‖Complex.log (z i) - (z i - 1)‖ ≤
          ∑ i : Fin (A.rowLength n), δ * ‖z i - 1‖ := by
            exact Finset.sum_le_sum fun i _ ↦ hterm i
      _ = δ * ∑ i : Fin (A.rowLength n), ‖z i - 1‖ := by
            rw [Finset.mul_sum]
  have hBudget :
      ∑ i : Fin (A.rowLength n), ‖z i - 1‖ ≤ t ^ (2 : ℕ) / 2 := by
    simpa [z] using sum_norm_charFun_sub_one_le A μ n t
  have hCoreLeB : t ^ (2 : ℕ) / 2 ≤ B := by
    dsimp [B]
    linarith
  have hδB : δ * B ≤ ε / 2 := by
    calc
      δ * B ≤ (ε / (2 * B)) * B := by
            gcongr
      _ = ε / 2 := by
            field_simp [hBpos.ne']
  have hBound :
      ‖(∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) t)) -
          ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1)‖ < ε := by
    calc
      ‖(∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) t)) -
          ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1)‖
          = ‖∑ i : Fin (A.rowLength n),
              (Complex.log (z i) - (z i - 1))‖ := by
                rw [Finset.sum_sub_distrib]
                simp [z]
      _ ≤ ∑ i : Fin (A.rowLength n), ‖Complex.log (z i) - (z i - 1)‖ := by
            simpa using
              (norm_sum_le (s := Finset.univ)
                (f := fun i : Fin (A.rowLength n) ↦ Complex.log (z i) - (z i - 1)))
      _ ≤ δ * ∑ i : Fin (A.rowLength n), ‖z i - 1‖ := hsum
      _ ≤ δ * (t ^ (2 : ℕ) / 2) := by
            gcongr
      _ ≤ δ * B := by
            gcongr
      _ ≤ ε / 2 := hδB
      _ < ε := by
            linarith
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hBound

omit hCentered [A.IsNormed μ] in
/-- Once every entry characteristic function stays in the principal
ball around `1`, the row-sum characteristic function is exactly `exp` of the sum of entry logs. -/
private lemma rowSumCharFun_eq_exp_sumLog_eventually_of_isNull
    (hNull : A.IsNull μ) (t : ℝ) :
    ∀ᶠ n in atTop,
      charFun (A.rowSumLaw μ n : Measure ℝ) t =
        Complex.exp
          (∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) t)) := by
  have hQuarter :
      ∀ᶠ n in atTop,
        ∀ i : Fin (A.rowLength n), ‖charFun (μ.map (A n i)) t - 1‖ ≤ (1 / 4 : ℝ) := by
    exact eventually_entryCharFunSubOne_le_of_isNull
      (A := A) (μ := μ) hNull t (by positivity)
  filter_upwards [hQuarter] with n hn
  have hentry_ne :
      ∀ i : Fin (A.rowLength n), charFun (μ.map (A n i)) t ≠ 0 := by
    intro i hzero
    have hone : ‖charFun (μ.map (A n i)) t - 1‖ = 1 := by
      simp [hzero]
    have hsmall : ‖charFun (μ.map (A n i)) t - 1‖ < 1 / 2 := by
      exact lt_of_le_of_lt (hn i) (by norm_num)
    linarith
  -- the theorem only needs the row-level exponential bridge; we postpone the
  -- stronger principal-branch identity for `Complex.log (charFun(rowSum))`.
  calc
    charFun (A.rowSumLaw μ n : Measure ℝ) t =
        ∏ i : Fin (A.rowLength n), charFun (μ.map (A n i)) t := by
          exact rowSumLaw_charFun_eq_prod_entryCharFun (A := A) (μ := μ) n t
    _ = ∏ i : Fin (A.rowLength n), Complex.exp (Complex.log (charFun (μ.map (A n i)) t)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          symm
          exact Complex.exp_log (hentry_ne i)
    _ = Complex.exp
          (∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) t)) := by
          symm
          exact Complex.exp_sum _ _

/-- At the single frequency `t = 1`, the null-array control and the
quadratic rowwise bound keep the whole sum of entry logarithms inside the principal strip, so the
row-sum logarithm is eventually the sum of the entry logarithms. -/
private lemma rowSumLawLog_eq_sumLogEntryCharFun_eventually_at_one
    (hNull : A.IsNull μ) :
    ∀ᶠ n in atTop,
      Complex.log (charFun (A.rowSumLaw μ n : Measure ℝ) (1 : ℝ)) =
        ∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) (1 : ℝ)) := by
  let s : ℕ → ℂ := fun n ↦
    ∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) (1 : ℝ))
  let u : ℕ → ℂ := fun n ↦
    ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) (1 : ℝ) - 1)
  have hBridge :=
    rowSumCharFun_eq_exp_sumLog_eventually_of_isNull (A := A) (μ := μ) hNull (1 : ℝ)
  have hSmallRem :
      ∀ᶠ n in atTop, ‖s n - u n‖ < 1 / 4 := by
    have hRem :=
      tendsto_sumLogEntryCharFun_sub_sumDefects
        (A := A) (μ := μ) hNull (1 : ℝ)
    exact hRem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hCoreBound : ∀ n : ℕ, ‖u n‖ ≤ 1 / 2 := by
    intro n
    calc
      ‖u n‖ ≤
          ∑ i : Fin (A.rowLength n), ‖charFun (μ.map (A n i)) (1 : ℝ) - 1‖ := by
            simpa [u] using
              (norm_sum_le (s := Finset.univ)
                (f := fun i : Fin (A.rowLength n) ↦
                  charFun (μ.map (A n i)) (1 : ℝ) - 1))
      _ ≤ (1 : ℝ) ^ (2 : ℕ) / 2 := by
            simpa [u] using sum_norm_charFun_sub_one_le A μ n (1 : ℝ)
      _ = 1 / 2 := by norm_num
  filter_upwards [hBridge, hSmallRem] with n hnBridge hnSmall
  have hNorm : ‖s n‖ < 1 := by
    have hTriangle : ‖s n‖ ≤ ‖s n - u n‖ + ‖u n‖ := by
      have hsdecomp : s n - u n + u n = s n := sub_add_cancel (s n) (u n)
      calc
        ‖s n‖ = ‖s n - u n + u n‖ := by
          exact congrArg norm hsdecomp.symm
        _ ≤ ‖s n - u n‖ + ‖u n‖ := norm_add_le _ _
    calc
      ‖s n‖ ≤ ‖s n - u n‖ + ‖u n‖ := hTriangle
      _ < 1 / 4 + 1 / 2 := by linarith [hnSmall, hCoreBound n]
      _ < 1 := by norm_num
  have himAbs : |(s n).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hNorm
  have himLower : -Real.pi < (s n).im := by
    have him : -1 < (s n).im := (abs_lt.mp himAbs).1
    linarith [Real.pi_gt_three]
  have himUpper : (s n).im ≤ Real.pi := by
    have him : (s n).im < 1 := (abs_lt.mp himAbs).2
    linarith [Real.pi_gt_three]
  -- Proof comment: the row-level exponential bridge is already available, so the only remaining
  -- work is to certify that the exponent stays in the principal strip and apply `Complex.log_exp`.
  calc
    Complex.log (charFun (A.rowSumLaw μ n : Measure ℝ) (1 : ℝ)) =
        Complex.log (Complex.exp (s n)) := by
          rw [hnBridge]
    _ = s n := Complex.log_exp himLower himUpper
    _ = ∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) (1 : ℝ)) := rfl

/-- The real-part gap between the centered quadratic kernel at frequency `1` and
its value at the origin is the explicit nonnegative function vanishing only at the origin. -/
private def centeredQuadraticCharFunKernelReGap : ℝ → ℝ :=
  fun x ↦ (centeredQuadraticCharFunKernel 1 x).re - (centeredQuadraticCharFunKernel 1 0).re

/-- The real-part kernel gap vanishes at `0`. -/
private lemma centeredQuadraticCharFunKernelReGap_apply_zero :
    centeredQuadraticCharFunKernelReGap 0 = 0 := by
  -- Proof comment: the gap compares the kernel with itself at the origin.
  simp [centeredQuadraticCharFunKernelReGap]

/-- Away from `0`, the real-part kernel gap is the explicit scalar
function `(cos x - 1) / x^2 + 1/2`. -/
private lemma centeredQuadraticCharFunKernelReGap_apply_ne_zero
    {x : ℝ} (hx : x ≠ 0) :
    centeredQuadraticCharFunKernelReGap x = (Real.cos x - 1) / x ^ (2 : ℕ) + 1 / 2 := by
  -- the real-part gap is read directly from the explicit nonzero kernel formula,
  -- not from the Taylor remainder used for continuity at the origin.
  have hxpow : x ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hx
  have hpowC : ((x : ℂ) ^ (2 : ℕ)) = ((x ^ (2 : ℕ) : ℝ) : ℂ) := by
    simp
  have hExpRe : (Complex.exp (((x : ℝ) : ℂ) * Complex.I)).re = Real.cos x := by
    simp
  have hQuotient :
      (((Complex.exp (((x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (x : ℝ)) /
          (((x : ℂ) ^ (2 : ℕ)))).re) = (Real.cos x - 1) / x ^ (2 : ℕ) := by
    have hNumRe :
        (Complex.exp (((x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (x : ℝ)).re =
          Real.cos x - 1 := by
      rw [Complex.sub_re, Complex.sub_re]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, hExpRe]
    rw [hpowC, Complex.div_re, Complex.normSq_ofReal, Complex.ofReal_re, Complex.ofReal_im, hNumRe]
    simp
    field_simp [hxpow]
  calc
    centeredQuadraticCharFunKernelReGap x =
        (((Complex.exp (((x : ℝ) : ℂ) * Complex.I) - 1 - Complex.I * (x : ℝ)) /
            (((x : ℂ) ^ (2 : ℕ)))).re) - (-(1 ^ (2 : ℕ) / 2 : ℝ)) := by
              simp [centeredQuadraticCharFunKernelReGap,
                centeredQuadraticCharFunKernel_apply_ne_zero (t := 1) (x := x) hx,
                centeredQuadraticCharFunKernel_apply_zero]
    _ = (Real.cos x - 1) / x ^ (2 : ℕ) + 1 / 2 := by
          rw [hQuotient]
          norm_num

/-- The real-part kernel gap is nonnegative everywhere. -/
private lemma centeredQuadraticCharFunKernelReGap_nonneg
    (x : ℝ) :
    0 ≤ centeredQuadraticCharFunKernelReGap x := by
  by_cases hx : x = 0
  · -- Proof comment: at the origin the gap vanishes exactly.
    rw [hx, centeredQuadraticCharFunKernelReGap_apply_zero]
  · rw [centeredQuadraticCharFunKernelReGap_apply_ne_zero hx]
    have hnum : 0 ≤ Real.cos x - 1 + x ^ (2 : ℕ) / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    have hxpow_nonneg : 0 ≤ x ^ (2 : ℕ) := by positivity
    -- Proof comment: the explicit formula is a positive denominator times the nonnegative
    -- remainder from the cosine quadratic lower bound.
    calc
      0 ≤ (Real.cos x - 1 + x ^ (2 : ℕ) / 2) / x ^ (2 : ℕ) := by
            exact div_nonneg hnum hxpow_nonneg
      _ = (Real.cos x - 1) / x ^ (2 : ℕ) + 1 / 2 := by
            have hxpow : x ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hx
            field_simp [hxpow]

/-- The real-part kernel gap is strictly positive away from `0`. -/
private lemma centeredQuadraticCharFunKernelReGap_pos
    {x : ℝ} (hx : x ≠ 0) :
    0 < centeredQuadraticCharFunKernelReGap x := by
  rw [centeredQuadraticCharFunKernelReGap_apply_ne_zero hx]
  have hnum : 0 < Real.cos x - 1 + x ^ (2 : ℕ) / 2 := by
    linarith [Real.one_sub_sq_div_two_lt_cos (x := x) hx]
  have hxpow_pos : 0 < x ^ (2 : ℕ) := by positivity
  -- Proof comment: strict positivity comes from the strict cosine remainder bound away from `0`.
  calc
    0 < (Real.cos x - 1 + x ^ (2 : ℕ) / 2) / x ^ (2 : ℕ) := by
          exact div_pos hnum hxpow_pos
    _ = (Real.cos x - 1) / x ^ (2 : ℕ) + 1 / 2 := by
          have hxpow : x ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hx
          field_simp [hxpow]

/-- The real-part kernel gap inherits continuity from the complex
kernel. -/
private lemma continuous_centeredQuadraticCharFunKernelReGap :
    Continuous centeredQuadraticCharFunKernelReGap := by
  -- Proof comment: the gap is just the real part of the continuous complex kernel minus a
  -- constant value at the origin.
  exact (Complex.continuous_re.comp
    (continuous_centeredQuadraticCharFunKernel (t := 1))).fun_sub continuous_const

/-- The real-part kernel gap has uniformly bounded oscillation. -/
private lemma centeredQuadraticCharFunKernelReGap_dist_bound :
    ∃ C : ℝ, ∀ x y : ℝ, dist (centeredQuadraticCharFunKernelReGap x)
      (centeredQuadraticCharFunKernelReGap y) ≤ C := by
  obtain ⟨C, hC⟩ := (centeredQuadraticCharFunKernelBCF 1).bounded
  have hGapBound : ∀ x : ℝ, |centeredQuadraticCharFunKernelReGap x| ≤ C := by
    intro x
    calc
      |centeredQuadraticCharFunKernelReGap x| =
          |((centeredQuadraticCharFunKernel 1 x - centeredQuadraticCharFunKernel 1 0).re)| := by
            simp [centeredQuadraticCharFunKernelReGap, Complex.sub_re]
      _ ≤ ‖centeredQuadraticCharFunKernel 1 x - centeredQuadraticCharFunKernel 1 0‖ := by
            simpa using
              (Complex.abs_re_le_norm
                (centeredQuadraticCharFunKernel 1 x - centeredQuadraticCharFunKernel 1 0))
      _ = dist (centeredQuadraticCharFunKernel 1 x) (centeredQuadraticCharFunKernel 1 0) := by
            simp [dist_eq_norm]
      _ ≤ C := by
        simpa only [coe_centeredQuadraticCharFunKernelBCF] using hC x 0
  refine ⟨2 * C, ?_⟩
  intro x y
  calc
    dist (centeredQuadraticCharFunKernelReGap x) (centeredQuadraticCharFunKernelReGap y) =
        |centeredQuadraticCharFunKernelReGap x - centeredQuadraticCharFunKernelReGap y| := by
          simp [Real.dist_eq]
    _ ≤ |centeredQuadraticCharFunKernelReGap x| + |centeredQuadraticCharFunKernelReGap y| := by
          simpa [sub_eq_add_neg] using
            (abs_sub_le (centeredQuadraticCharFunKernelReGap x) 0
              (centeredQuadraticCharFunKernelReGap y))
    _ ≤ C + C := by
          gcongr <;> exact hGapBound _
    _ = 2 * C := by ring

/-- The real-part kernel gap is a bounded continuous test function on
`ℝ`. -/
private def centeredQuadraticCharFunKernelReGapBCF : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨centeredQuadraticCharFunKernelReGap, continuous_centeredQuadraticCharFunKernelReGap⟩
    (centeredQuadraticCharFunKernelReGap_dist_bound.choose)
    (centeredQuadraticCharFunKernelReGap_dist_bound.choose_spec)

/-- Every tail `{x | ε < |x|}` sees a uniform positive lower bound for
the real-part kernel gap. -/
private lemma centeredQuadraticCharFunKernelReGap_pos_on_tail
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ x : ℝ, ε < |x| → c ≤ centeredQuadraticCharFunKernelReGap x := by
  let R : ℝ := max ε 4
  have hRgeε : ε ≤ R := le_max_left ε 4
  have hRge4 : (4 : ℝ) ≤ R := le_max_right ε 4
  have hCont : Continuous centeredQuadraticCharFunKernelReGap :=
    continuous_centeredQuadraticCharFunKernelReGap
  obtain ⟨xPos, hxPosMem, hxPosMin⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc ε R)).exists_isMinOn
      ⟨ε, by simp [R, hRgeε]⟩
      hCont.continuousOn
  obtain ⟨xNeg, hxNegMem, hxNegMin⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-R) (-ε))).exists_isMinOn
      ⟨-ε, by simp [R, hRgeε]⟩
      hCont.continuousOn
  have hPosLower :
      ∀ x ∈ Set.Icc ε R,
        centeredQuadraticCharFunKernelReGap xPos ≤ centeredQuadraticCharFunKernelReGap x := by
    intro x hx
    exact hxPosMin hx
  have hNegLower :
      ∀ x ∈ Set.Icc (-R) (-ε),
        centeredQuadraticCharFunKernelReGap xNeg ≤ centeredQuadraticCharFunKernelReGap x := by
    intro x hx
    exact hxNegMin hx
  have hPosPos : 0 < centeredQuadraticCharFunKernelReGap xPos := by
    have hxPosNe : xPos ≠ 0 := by
      linarith [hε, hxPosMem.1]
    exact centeredQuadraticCharFunKernelReGap_pos hxPosNe
  have hNegPos : 0 < centeredQuadraticCharFunKernelReGap xNeg := by
    have hxNegNe : xNeg ≠ 0 := by
      linarith [hε, hxNegMem.2]
    exact centeredQuadraticCharFunKernelReGap_pos hxNegNe
  let c : ℝ := min (centeredQuadraticCharFunKernelReGap xPos)
    (min (centeredQuadraticCharFunKernelReGap xNeg) (1 / 8 : ℝ))
  have hc : 0 < c := by
    dsimp [c]
    refine lt_min hPosPos ?_
    refine lt_min hNegPos ?_
    norm_num
  refine ⟨c, hc, ?_⟩
  intro x hxTail
  by_cases hFar : R < |x|
  · have hAbsPos : 0 < |x| := lt_trans (lt_of_lt_of_le (by norm_num) hRge4) hFar
    have hx0 : x ≠ 0 := abs_pos.mp hAbsPos
    have hsqPos : 0 < x ^ (2 : ℕ) := by positivity
    have hsqGe : (16 : ℝ) ≤ x ^ (2 : ℕ) := by
      have hAbsGe : (4 : ℝ) ≤ |x| := le_trans hRge4 (le_of_lt hFar)
      nlinarith [sq_abs x, hAbsGe]
    have hInv : (1 : ℝ) / x ^ (2 : ℕ) ≤ 1 / 16 := by
      exact one_div_le_one_div_of_le (by norm_num : 0 < (16 : ℝ)) hsqGe
    have hTwoDiv : (2 : ℝ) / x ^ (2 : ℕ) ≤ 1 / 8 := by
      calc
        (2 : ℝ) / x ^ (2 : ℕ) = 2 * ((1 : ℝ) / x ^ (2 : ℕ)) := by
          field_simp [hx0, hx0, hx0, hx0]
        _ ≤ 2 * (1 / 16) := by
          gcongr
        _ = 1 / 8 := by norm_num
    have hCosLower : (-2 : ℝ) ≤ Real.cos x - 1 := by
      linarith [Real.neg_one_le_cos x]
    have hDivLower : (-2 : ℝ) / x ^ (2 : ℕ) ≤ (Real.cos x - 1) / x ^ (2 : ℕ) := by
      exact div_le_div_of_nonneg_right hCosLower hsqPos.le
    have hGapLower : -(1 / 8 : ℝ) ≤ (Real.cos x - 1) / x ^ (2 : ℕ) := by
      have hAux : -(1 / 8 : ℝ) ≤ (-2 : ℝ) / x ^ (2 : ℕ) := by
        simpa [neg_div] using neg_le_neg hTwoDiv
      exact le_trans hAux hDivLower
    have hcLe : c ≤ (1 / 8 : ℝ) := by
      dsimp [c]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    -- Proof comment: far from the origin, the explicit gap formula has the uniform bound
    -- `gap(x) ≥ 1 / 2 - 2 / x^2 ≥ 1 / 8`.
    calc
      c ≤ (1 / 8 : ℝ) := hcLe
      _ ≤ centeredQuadraticCharFunKernelReGap x := by
        rw [centeredQuadraticCharFunKernelReGap_apply_ne_zero hx0]
        linarith
  · have hAbsLe : |x| ≤ R := le_of_not_gt hFar
    by_cases hxNonneg : 0 ≤ x
    · have hxMem : x ∈ Set.Icc ε R := by
        constructor
        · have : ε < x := by simpa [abs_of_nonneg hxNonneg] using hxTail
          linarith
        · simpa [abs_of_nonneg hxNonneg] using hAbsLe
      have hcLe : c ≤ centeredQuadraticCharFunKernelReGap xPos := by
        dsimp [c]
        exact min_le_left _ _
      exact le_trans hcLe (hPosLower x hxMem)
    · have hxNeg : x < 0 := lt_of_not_ge hxNonneg
      have hxMem : x ∈ Set.Icc (-R) (-ε) := by
        constructor
        · have : -x ≤ R := by simpa [abs_of_neg hxNeg] using hAbsLe
          linarith
        · have : ε < -x := by simpa [abs_of_neg hxNeg] using hxTail
          linarith
      have hcLe : c ≤ centeredQuadraticCharFunKernelReGap xNeg := by
        dsimp [c]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      exact le_trans hcLe (hNegLower x hxMem)

omit [A.IsIndependent μ] in
/-- Integrating the real-part kernel gap is the same as taking the
real part of the complex kernel integral and adding `1 / 2`. -/
private lemma integral_kernelGap_eq_re_kernelIntegral_add_half
    (n : ℕ) :
    ∫ x, centeredQuadraticCharFunKernelReGapBCF x
      ∂(A.varianceWeightedRowLaw μ n : Measure ℝ) =
      (∫ x, centeredQuadraticCharFunKernelBCF 1 x
        ∂(A.varianceWeightedRowLaw μ n : Measure ℝ)).re + 1 / 2 := by
  let ν : Measure ℝ := (A.varianceWeightedRowLaw μ n : Measure ℝ)
  have hKernelInt :
      Integrable (fun x : ℝ ↦ centeredQuadraticCharFunKernelBCF 1 x) ν :=
    BoundedContinuousFunction.integrable (μ := ν) (centeredQuadraticCharFunKernelBCF 1)
  have hReInt :
      Integrable (fun x : ℝ ↦ (centeredQuadraticCharFunKernelBCF 1 x : ℂ).re) ν :=
    hKernelInt.re
  -- Proof comment: convert the real-valued gap back into the real part of the complex kernel, then
  -- move `re` through the integral and use the explicit origin value `-1/2`.
  change ∫ x, centeredQuadraticCharFunKernelReGap x ∂ν =
    (∫ x, centeredQuadraticCharFunKernelBCF 1 x ∂ν).re + 1 / 2
  calc
    ∫ x, centeredQuadraticCharFunKernelReGap x ∂ν =
        ∫ x, ((centeredQuadraticCharFunKernelBCF 1 x : ℂ).re -
          (centeredQuadraticCharFunKernel 1 0).re) ∂ν := by
            simp [centeredQuadraticCharFunKernelReGap]
    _ = ∫ x, (centeredQuadraticCharFunKernelBCF 1 x : ℂ).re ∂ν -
          ∫ x, (centeredQuadraticCharFunKernel 1 0).re ∂ν := by
            rw [integral_sub hReInt (integrable_const _)]
    _ = ∫ x, (centeredQuadraticCharFunKernelBCF 1 x : ℂ).re ∂ν -
          (centeredQuadraticCharFunKernel 1 0).re := by
            rw [integral_const, probReal_univ, one_smul]
    _ = (∫ x, centeredQuadraticCharFunKernelBCF 1 x ∂ν).re -
          (centeredQuadraticCharFunKernel 1 0).re := by
            congr 1
            exact integral_re hKernelInt
    _ = (∫ x, centeredQuadraticCharFunKernelBCF 1 x ∂ν).re + 1 / 2 := by
          simp [centeredQuadraticCharFunKernel_apply_zero]

omit [A.IsIndependent μ] in
/-- A uniform positive lower bound for the real-part kernel gap on a
tail set forces the corresponding tail mass to be bounded by the full gap integral. -/
private lemma tailMeasure_le_gapIntegral
    {ε c : ℝ}
    (hcTail : ∀ x : ℝ, ε < |x| → c ≤ centeredQuadraticCharFunKernelReGap x)
    (n : ℕ) :
    c * (A.varianceWeightedRowLaw μ n : Measure ℝ).real {x | ε < |x|} ≤
      ∫ x, centeredQuadraticCharFunKernelReGapBCF x
        ∂(A.varianceWeightedRowLaw μ n : Measure ℝ) := by
  let ν : Measure ℝ := (A.varianceWeightedRowLaw μ n : Measure ℝ)
  let s : Set ℝ := {x | ε < |x|}
  have hs : MeasurableSet s := by
    exact measurableSet_lt measurable_const
      (continuous_abs : Continuous (fun x : ℝ ↦ |x|)).measurable
  have hLeftInt : Integrable (s.indicator fun _ : ℝ ↦ c) ν := by
    exact (integrable_const c).indicator hs
  have hRightInt : Integrable centeredQuadraticCharFunKernelReGap ν := by
    exact BoundedContinuousFunction.integrable (μ := ν) centeredQuadraticCharFunKernelReGapBCF
  have hPointwise :
      ∀ᵐ x ∂ν, s.indicator (fun _ : ℝ ↦ c) x ≤ centeredQuadraticCharFunKernelReGap x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ s
    · exact by simpa [s, hx] using hcTail x hx
    · simp [s, hx, centeredQuadraticCharFunKernelReGap_nonneg]
  have hMono :
      ∫ x, s.indicator (fun _ : ℝ ↦ c) x ∂ν ≤
        ∫ x, centeredQuadraticCharFunKernelReGap x ∂ν := by
    exact integral_mono_ae hLeftInt hRightInt hPointwise
  -- Proof comment: compare the tail indicator against the nonnegative gap pointwise, then rewrite
  -- the indicator integral back as the tail mass multiplied by the uniform lower bound `c`.
  calc
    c * ν.real s = ∫ x, s.indicator (fun _ : ℝ ↦ c) x ∂ν := by
          rw [mul_comm]
          symm
          simpa [s, smul_eq_mul] using integral_indicator_const c hs
    _ ≤ ∫ x, centeredQuadraticCharFunKernelReGap x ∂ν := hMono
    _ = ∫ x, centeredQuadraticCharFunKernelReGapBCF x ∂ν := rfl

/-- If the summed characteristic-function defects at frequency one tend to `-1/2`, the
variance-weighted row laws have vanishing tails outside every neighborhood of zero. -/
private lemma weightedRowLaw_tail_tendsto_zero_of_sum_at_one
    (hSum1 :
      Tendsto
        (fun n ↦ ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) (1 : ℝ) - 1))
        atTop
        (𝓝 ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (A.varianceWeightedRowLaw μ n : Measure ℝ).real {x | ε < |x|})
      atTop
      (𝓝 0) := by
  obtain ⟨c, hc, hcTail⟩ :=
    centeredQuadraticCharFunKernelReGap_pos_on_tail hε
  have hKernel :
      Tendsto
        (fun n ↦
          ∫ x, centeredQuadraticCharFunKernelBCF 1 x
            ∂(A.varianceWeightedRowLaw μ n : Measure ℝ))
        atTop
        (𝓝 ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
    have hEq :
        (fun n ↦
          ∫ x, centeredQuadraticCharFunKernelBCF 1 x
            ∂(A.varianceWeightedRowLaw μ n : Measure ℝ)) =
          (fun n ↦
            ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) (1 : ℝ) - 1)) := by
      funext n
      symm
      exact
        sum_entryCharFun_sub_one_eq_weightedIntegral
          (A := A) (μ := μ) (t := 1) n
    rw [hEq]
    exact hSum1
  have hGapIntegral :
      Tendsto
        (fun n ↦
          ∫ x, centeredQuadraticCharFunKernelReGapBCF x
            ∂(A.varianceWeightedRowLaw μ n : Measure ℝ))
        atTop
        (𝓝 0) := by
    have hRe :
        Tendsto
          (fun n ↦
            (∫ x, centeredQuadraticCharFunKernelBCF 1 x
              ∂(A.varianceWeightedRowLaw μ n : Measure ℝ)).re)
          atTop
          (𝓝 (((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ)).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp hKernel
    have hEq :
        (fun n ↦
          ∫ x, centeredQuadraticCharFunKernelReGapBCF x
            ∂(A.varianceWeightedRowLaw μ n : Measure ℝ)) =
          (fun n ↦
            (∫ x, centeredQuadraticCharFunKernelBCF 1 x
              ∂(A.varianceWeightedRowLaw μ n : Measure ℝ)).re + 1 / 2) := by
      funext n
      simpa using
        integral_kernelGap_eq_re_kernelIntegral_add_half
          (A := A) (μ := μ) n
    rw [hEq]
    have hAdd :
        Tendsto
          (fun n ↦
            (∫ x, centeredQuadraticCharFunKernelBCF 1 x
              ∂(A.varianceWeightedRowLaw μ n : Measure ℝ)).re + 1 / 2)
          atTop
          (𝓝 (((( -(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ)).re) + 1 / 2)) :=
      hRe.add tendsto_const_nhds
    simpa using hAdd
  have hScaled :
      Tendsto
        (fun n ↦ c * (A.varianceWeightedRowLaw μ n : Measure ℝ).real {x | ε < |x|})
        atTop
        (𝓝 0) := by
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hGapIntegral ?_ ?_
    · intro n
      positivity
    · intro n
      exact tailMeasure_le_gapIntegral (A := A) (μ := μ) hcTail n
  -- Proof comment: once the gap integral tends to `0`, the positive tail lower bound turns the
  -- weighted-row tail mass into a squeezed scalar multiple that also tends to `0`.
  simpa [hc.ne', mul_assoc, mul_left_comm, mul_comm] using hScaled.const_mul c⁻¹

/-- If the summed characteristic-function defects at frequency one tend to `-1/2`, the
variance-weighted row laws converge weakly to the Dirac probability at zero. -/
private lemma tendsto_weightedRowLaw_diracZero_of_sum_at_one
    (hSum1 :
      Tendsto
        (fun n ↦ ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) (1 : ℝ) - 1))
        atTop
        (𝓝 ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ)))) :
    Tendsto (fun n ↦ A.varianceWeightedRowLaw μ n) atTop (𝓝 (diracProba (0 : ℝ))) := by
  -- Proof comment: the single-frequency tail-collapse lemma already gives the tail criterion from
  -- which the generic bounded-continuous test-function argument identifies the weak limit as `δ₀`.
  refine ProbabilityMeasure.tendsto_diracProba_zero_of_tail ?_
  intro ε hε
  exact
    weightedRowLaw_tail_tendsto_zero_of_sum_at_one
      (A := A) (μ := μ) hSum1 hε

/-- The Lindeberg condition implies both the null-array property and
weak convergence of the row-sum laws to `𝒩(0, 1)`. -/
private lemma isNull_and_tendsto_gaussian_of_lindeberg
    (hLindeberg : A.SatisfiesLindebergCondition μ) :
    A.IsNull μ ∧
      Tendsto (A.rowSumLaw μ) atTop
        (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  have hNull : A.IsNull μ :=
    isNull_of_satisfiesLindebergCondition (A := A) (μ := μ) hLindeberg
  have hWeighted :
      Tendsto (fun n ↦ A.varianceWeightedRowLaw μ n) atTop (𝓝 (diracProba (0 : ℝ))) :=
    A.tendsto_varianceWeightedRowLaw μ hLindeberg
  refine ⟨hNull, ?_⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun (μ := A.rowSumLaw μ)
    (μ₀ := (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) ?_
  intro t
  let s : ℕ → ℂ := fun n ↦
    ∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) t)
  let u : ℕ → ℂ := fun n ↦
    ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1)
  have hMiddle :
      Tendsto u atTop (𝓝 ((-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
    simpa [u] using
      tendsto_entryCharFun_sub_one_sum_of_weightedLaw
        (A := A) (μ := μ) t hWeighted
  have hDiffZero :
      Tendsto (fun n ↦ s n - u n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [s, u] using
      tendsto_sumLogEntryCharFun_sub_sumDefects
        (A := A) (μ := μ) hNull t
  have hSumLogs :
      Tendsto s atTop (𝓝 ((-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
    have hsdecomp : s = fun n ↦ (s n - u n) + u n := by
      funext n
      exact (sub_add_cancel (s n) (u n)).symm
    rw [hsdecomp]
    simpa using hDiffZero.add hMiddle
  have hExp :
      Tendsto (fun n ↦ Complex.exp (s n)) atTop
        (𝓝 (Complex.exp ((-(t ^ (2 : ℕ) / 2 : ℝ) : ℂ)))) := by
    exact Complex.continuous_exp.continuousAt.tendsto.comp hSumLogs
  have hBridge :
      (fun n ↦ charFun (A.rowSumLaw μ n : Measure ℝ) t) =ᶠ[atTop]
        fun n ↦ Complex.exp (s n) :=
    rowSumCharFun_eq_exp_sumLog_eventually_of_isNull (A := A) (μ := μ) hNull t
  -- Proof comment: the forward implication combines the middle-object limit with the logarithmic
  -- linearization remainder and the row-level exponential bridge.
  simpa [s, ProbabilityTheory.charFun_gaussianReal, neg_div] using hExp.congr' hBridge.symm

/-- The null-array condition together with Gaussian weak convergence of
the row sums implies the Lindeberg condition. -/
private lemma lindeberg_of_isNull_and_tendsto_gaussian
    (hConclusion :
      A.IsNull μ ∧
        Tendsto (A.rowSumLaw μ) atTop
          (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)))) :
    A.SatisfiesLindebergCondition μ := by
  rcases hConclusion with ⟨hNull, hGaussian⟩
  let s : ℕ → ℂ := fun n ↦
    ∑ i : Fin (A.rowLength n), Complex.log (charFun (μ.map (A n i)) (1 : ℝ))
  let u : ℕ → ℂ := fun n ↦
    ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) (1 : ℝ) - 1)
  have hRowChar :
      Tendsto
        (fun n ↦ charFun (A.rowSumLaw μ n : Measure ℝ) (1 : ℝ))
        atTop
        (𝓝 (Complex.exp ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ)))) :=
    rowSumLaw_charFun_tendsto_gaussian (A := A) (μ := μ) hGaussian (1 : ℝ)
  have hMem :
      Complex.exp ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
    simpa using
      (Complex.ofReal_mem_slitPlane.2
        (Real.exp_pos (-(1 ^ (2 : ℕ) / 2 : ℝ))))
  have hLogEval :
      Complex.log (Complex.exp (-(1 ^ (2 : ℕ) / 2 : ℝ))) =
        ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ)) := by
    calc
      Complex.log (Complex.exp (-(1 ^ (2 : ℕ) / 2 : ℝ))) =
          Complex.log (((Real.exp (-(1 ^ (2 : ℕ) / 2 : ℝ))) : ℝ) : ℂ) := by
            simp
      _ = (((Real.exp (-(1 ^ (2 : ℕ) / 2 : ℝ))).log : ℝ) : ℂ) := by
            symm
            exact Complex.ofReal_log (show 0 ≤ Real.exp (-(1 ^ (2 : ℕ) / 2 : ℝ)) by positivity)
      _ = ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ)) := by
            simp
  have hRowLog :
      Tendsto
        (fun n ↦ Complex.log (charFun (A.rowSumLaw μ n : Measure ℝ) (1 : ℝ)))
        atTop
        (𝓝 ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
    rw [← hLogEval]
    exact hRowChar.clog hMem
  have hSumLogs :
      Tendsto s atTop (𝓝 ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
    exact
      hRowLog.congr'
        (rowSumLawLog_eq_sumLogEntryCharFun_eventually_at_one
          (A := A) (μ := μ) hNull)
  have hDiffZero :
      Tendsto (fun n ↦ s n - u n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [s, u] using
      tendsto_sumLogEntryCharFun_sub_sumDefects
        (A := A) (μ := μ) hNull (1 : ℝ)
  have hSum1 :
      Tendsto u atTop (𝓝 ((-(1 ^ (2 : ℕ) / 2 : ℝ) : ℂ))) := by
    have huEq : u = fun n ↦ s n - (s n - u n) := by
      funext n
      exact (sub_sub_cancel (s n) (u n)).symm
    rw [huEq]
    simpa using hSumLogs.sub hDiffZero
  refine (satisfiesLindebergCondition_iff (A := A) (μ := μ)).2 ?_
  intro ε hε
  have hTail :
      Tendsto
        (fun n ↦ (A.varianceWeightedRowLaw μ n : Measure ℝ).real {x | ε < |x|})
        atTop
        (𝓝 0) :=
    weightedRowLaw_tail_tendsto_zero_of_sum_at_one
      (A := A) (μ := μ) hSum1 hε
  have hEq :
      (fun n ↦ (A.varianceWeightedRowLaw μ n : Measure ℝ).real {x | ε < |x|}) =
        (fun n ↦
          ∑ i : Fin (A.rowLength n),
            ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ) := by
    funext n
    rw [varianceWeightedRowLaw_toMeasure]
    exact A.varianceWeightedRowMeasure_tail_eq μ ε n
  rw [hEq] at hTail
  exact hTail

/-- For an independent centered and normed array of real random variables, the
Lindeberg condition is equivalent to saying that the array is null and that the laws of the row
sums converge weakly to the standard Gaussian law `𝒩(0, 1)`. -/
theorem lindeberg_feller_central_limit_theorem
    :
    A.SatisfiesLindebergCondition μ ↔
      A.IsNull μ ∧
        Tendsto (A.rowSumLaw μ) atTop
          (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  constructor
  · intro hLindeberg
    exact
      isNull_and_tendsto_gaussian_of_lindeberg
        (A := A) (μ := μ) hLindeberg
  · intro hConclusion
    exact
      lindeberg_of_isNull_and_tendsto_gaussian
        (A := A) (μ := μ) hConclusion

end

section

variable (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
variable [A.IsIndependent μ] [A.IsNormed μ]

/-- For an independent normed real array satisfying the Lindeberg condition, the principal
logarithm of the row-sum characteristic function converges to the Gaussian exponent
`-t² / 2` at each fixed frequency `t`. -/
private theorem rowSumLawLog_tendstoGaussianExponent
    (hLindeberg : A.SatisfiesLindebergCondition μ) (t : ℝ) :
    Tendsto
      (fun n ↦ Complex.log (charFun (A.rowSumLaw μ n : Measure ℝ) t))
      atTop (𝓝 (Complex.ofReal (-(t ^ (2 : ℕ) / 2)))) := by
  let r : ℝ := -(t ^ 2 / 2)
  have hGaussian :=
    (isNull_and_tendsto_gaussian_of_lindeberg A μ
      (hCentered := hLindeberg.toIsCentered) hLindeberg).2
  have hChar := rowSumLaw_charFun_tendsto_gaussian A μ hGaussian t
  have hExp : (Real.exp r : ℂ) = Complex.exp (-↑(t ^ (2 : ℕ) / 2 : ℝ)) := by
    rw [Complex.ofReal_exp]
    exact congrArg Complex.exp (Complex.ofReal_neg _)
  rw [← hExp] at hChar
  have hSlit : (Real.exp r : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.2 (Real.exp_pos r)
  have hLog := hChar.clog hSlit
  rwa [← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp] at hLog

/-- For an independent normed real array satisfying the Lindeberg condition, at every fixed
frequency the principal logarithm of the row-sum characteristic function differs from the sum
of the entry characteristic-function increments `φₙ,ᵢ(t) - 1` by a term whose norm tends
to zero. -/
theorem rowSumLaw_log_sub_sum_entryCharFun_tendsto_zero
    (hLindeberg : A.SatisfiesLindebergCondition μ) (t : ℝ) :
    Tendsto
      (fun n ↦
        ‖Complex.log (charFun (A.rowSumLaw μ n : Measure ℝ) t) -
            ∑ i : Fin (A.rowLength n), (charFun (μ.map (A n i)) t - 1)‖)
      atTop (𝓝 0) := by
  have hRowLog := rowSumLawLog_tendstoGaussianExponent A μ hLindeberg t
  have hSumEntry :=
    tendsto_entryCharFun_sub_one_sum_of_weightedLaw A μ
      (hCentered := hLindeberg.toIsCentered) t (A.tendsto_varianceWeightedRowLaw μ hLindeberg)
  rw [Complex.ofReal_neg] at hRowLog
  apply tendsto_zero_iff_norm_tendsto_zero.1
  simpa only [sub_self] using hRowLog.sub hSumEntry

end

end RealRandomVariableArray
