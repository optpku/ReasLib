/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Moments.RootGrowth
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.ComplexMGF
import ReasLib.MeasureTheory.Measure.CharacteristicFunction.Taylor
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Determining real probability laws from their moments

A real probability law is moment determinate if it has finite absolute moments
of every order and its sequence of raw moments uniquely identifies the law. An exponential moment of the absolute value yields
both moment determinacy and a real-analytic characteristic function. The
module derives determinacy from growth bounds on absolute moments and for
bounded random variables.

If conditioning on an event of positive probability preserves every moment of
a moment-determinate variable, it also preserves the variable's law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

noncomputable section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

namespace MeasureTheory.Measure

/-- A law on `ℝ` is moment determinate if it is a probability measure, has genuine finite absolute
moments of every order, and every comparison probability law with the same finite moments is equal
to it. -/
@[expose] def IsMomentDeterminate (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ) ∧
    ∀ ⦃ν : Measure ℝ⦄, IsProbabilityMeasure ν →
      (∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν) →
      (∀ n : ℕ, moment id n μ = moment id n ν) →
      μ = ν

/-- Moment determinacy is exactly the conjunction of being a probability law, having all absolute
moments finite, and uniqueness among probability laws on `ℝ` with the same genuinely finite
moments. -/
@[simp]
theorem isMomentDeterminate_iff (μ : Measure ℝ) :
    Measure.IsMomentDeterminate μ ↔
      IsProbabilityMeasure μ ∧
        (∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ) ∧
        ∀ ⦃ν : Measure ℝ⦄, IsProbabilityMeasure ν →
          (∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν) →
          (∀ n : ℕ, moment id n μ = moment id n ν) →
          μ = ν := by
  rfl

/-- A moment-determinate law has finite absolute moments of every order. -/
theorem IsMomentDeterminate.integrable_abs_pow {μ : Measure ℝ}
    (hμ : Measure.IsMomentDeterminate μ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) μ :=
  hμ.2.1 n

/-- A moment-determinate law is equal to every probability law on `ℝ` with the same genuinely
finite moments. -/
theorem IsMomentDeterminate.eq_of_forall_moment_eq {μ ν : Measure ℝ}
    (hμ : Measure.IsMomentDeterminate μ) [IsProbabilityMeasure ν]
    (hν_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν)
    (h_moments : ∀ n : ℕ, moment id n μ = moment id n ν) :
    μ = ν :=
  hμ.2.2 inferInstance hν_moments h_moments

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- A real random variable is moment determinate if it is measurable and its law is moment
determinate. -/
@[expose] def IsMomentDeterminate (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ Measure.IsMomentDeterminate (P.map X)

/-- The random-variable moment-determinacy predicate is exactly measurability together with the
law-level predicate on the pushforward law. -/
@[simp]
theorem isMomentDeterminate_iff (P : Measure Ω) (X : Ω → ℝ) :
    IsMomentDeterminate P X ↔ Measurable X ∧ Measure.IsMomentDeterminate (P.map X) := by
  rfl

/-- An absolute power is integrable against the law of a measurable function exactly when
the same absolute power of the function is integrable against the original measure. -/
private theorem integrable_abs_pow_map_iff (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X)
    (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) (P.map X) ↔ Integrable (fun ω ↦ |X ω| ^ n) P := by
  exact integrable_map_measure
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ n) (P.map X))
    hX.aemeasurable

/-- The raw moment of the law of a measurable function equals the corresponding moment
of the function under the original measure. -/
private theorem moment_id_map_eq (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (n : ℕ) :
    moment id n (P.map X) = moment X n P := by
  rw [moment, moment]
  simpa using
    (integral_map hX.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n) (P.map X)))

/-- If `X` is moment determinate, then any other measurable real random variable with genuinely
finite absolute moments of every order and the same moments has the same law. -/
theorem IsMomentDeterminate.map_eq {P : Measure Ω} {X : Ω → ℝ} (hX_det : IsMomentDeterminate P X)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q] (Y : Ω' → ℝ)
    (hY : Measurable Y) (hY_moments : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) Q)
    (h_moments : ∀ n : ℕ, moment X n P = moment Y n Q) :
    P.map X = Q.map Y := by
  rcases hX_det with ⟨hX, hPX_det⟩
  exact hPX_det.2.2 (Measure.isProbabilityMeasure_map hY.aemeasurable)
    (fun n ↦ (integrable_abs_pow_map_iff Q hY n).2 (hY_moments n))
    (fun n ↦ by
      simpa [moment_id_map_eq P hX n, moment_id_map_eq Q hY n] using h_moments n)

end ProbabilityTheory

namespace MeasureTheory

/-- Even raw moments on `ℝ` agree with the corresponding even absolute
moments. -/
private theorem moment_even_eq_absMoment (η : Measure ℝ) (n : ℕ) :
    moment id (2 * n) η = moment (fun x : ℝ ↦ |x|) (2 * n) η := by
  -- Proof comment: the even power of a real number is unchanged by inserting an absolute value.
  rw [moment, moment]
  congr with x
  simpa [pow_mul] using congrArg (fun y : ℝ ↦ y ^ n) (sq_abs x)

/-- The complex-valued integral of `x^n` is the complex cast of the
`n`th raw moment. -/
private theorem complexIntegral_pow_eq_moment (η : Measure ℝ) (n : ℕ)
    (hη_moment : Integrable (fun x : ℝ ↦ |x| ^ n) η) :
    ∫ x, (x : ℂ) ^ n ∂η = (moment id n η : ℂ) := by
  -- Proof comment: cast the real power integral to `ℂ`; the integrability hypothesis supplies the
  -- real moment integral.
  have hpow : Integrable (fun x : ℝ ↦ x ^ n) η := by
    refine Integrable.mono' hη_moment ?_ ?_
    · fun_prop
    · filter_upwards with x
      simp [Real.norm_eq_abs, abs_pow]
  calc
    ∫ x, (x : ℂ) ^ n ∂η = ∫ x, ((x ^ n : ℝ) : ℂ) ∂η := by
      simp
    _ = (∫ x, x ^ n ∂η : ℝ) := by
      rw [integral_complex_ofReal]
    _ = (moment id n η : ℂ) := by
      rfl

/-- Exponential `|x|`-integrability at a positive rate makes the
characteristic function analytic on all of `ℝ`. -/
private theorem analyticOn_charFun_of_integrableExpAbs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (h_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ) :
    AnalyticOn ℝ (charFun μ) Set.univ := by
  -- Route correction: compose the strip analyticity of `complexMGF id μ` with the linear map
  -- `x ↦ (x : ℂ) * I` instead of trying to transport analyticity along a separate restriction API.
  have ht_mem : t ∈ ProbabilityTheory.integrableExpSet id μ := by
    -- Proof comment: the positive phase `exp (t * x)` is pointwise dominated by `exp (t * |x|)`.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (le_abs_self x) ht.le
  have hneg_mem : -t ∈ ProbabilityTheory.integrableExpSet id μ := by
    -- Proof comment: the negative phase `exp (-t * x)` is also dominated by `exp (t * |x|)`.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hx : -x ≤ |x| := by simpa using (neg_le_abs x)
      have hmul := mul_le_mul_of_nonneg_left hx ht.le
      simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hzero_int : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id μ) := by
    -- Proof comment: convexity of the exponential-integrability interval puts the midpoint `0`
    -- strictly inside once both endpoints `-t` and `t` belong to it.
    have hstrip :
        Set.Ioo (-t) t ⊆ interior (ProbabilityTheory.integrableExpSet id μ) := by
      rw [isOpen_Ioo.subset_interior_iff]
      exact ProbabilityTheory.convex_integrableExpSet.Ioo_subset_of_mem_closure
        (subset_closure hneg_mem) (subset_closure ht_mem)
    exact hstrip <| by constructor <;> linarith
  intro s hs
  -- Proof comment: every imaginary-axis point has real part `0`, so the strip analyticity applies
  -- uniformly and we only need to compose with the analytic map `x ↦ (x : ℂ) * I`.
  have hz :
      (((s : ℂ) * Complex.I).re) ∈ interior (ProbabilityTheory.integrableExpSet id μ) := by
    simpa using hzero_int
  have hmgf :
      AnalyticAt ℂ (ProbabilityTheory.complexMGF id μ) ((s : ℂ) * Complex.I) :=
    ProbabilityTheory.analyticAt_complexMGF (X := id) (μ := μ) (z := (s : ℂ) * Complex.I) hz
  have haxis : AnalyticAt ℂ (fun z : ℂ ↦ z * Complex.I) s := by
    exact analyticAt_id.fun_mul analyticAt_const
  have hcomp :
      AnalyticAt ℂ
        (ProbabilityTheory.complexMGF id μ ∘ fun z : ℂ ↦ z * Complex.I) s := by
    exact
      AnalyticAt.comp
        (g := ProbabilityTheory.complexMGF id μ)
        (f := fun z : ℂ ↦ z * Complex.I)
        hmgf haxis
  have hre :
      AnalyticAt ℝ
        (fun y : ℝ ↦ (ProbabilityTheory.complexMGF id μ ((y : ℂ) * Complex.I)).re) s := by
    simpa [Function.comp] using hcomp.re_ofReal
  have him :
      AnalyticAt ℝ
        (fun y : ℝ ↦ (ProbabilityTheory.complexMGF id μ ((y : ℂ) * Complex.I)).im) s := by
    simpa [Function.comp] using hcomp.im_ofReal
  have hpair :
      AnalyticAt ℝ
        (fun y : ℝ ↦
          ((ProbabilityTheory.complexMGF id μ ((y : ℂ) * Complex.I)).re,
            (ProbabilityTheory.complexMGF id μ ((y : ℂ) * Complex.I)).im)) s := by
    exact hre.prod him
  have hcompReal :
      AnalyticAt ℝ
        (ProbabilityTheory.complexMGF id μ ∘ fun y : ℝ ↦ (y : ℂ) * Complex.I) s := by
    convert (Complex.equivRealProdCLM.symm.analyticAt _).comp hpair using 1
    funext y
    exact (Complex.equivRealProdCLM.symm_apply_apply
      (ProbabilityTheory.complexMGF id μ ((y : ℂ) * Complex.I))).symm
  have hchar :
      (ProbabilityTheory.complexMGF id μ ∘ fun y : ℝ ↦ (y : ℂ) * Complex.I) = charFun μ := by
    funext y
    simpa [Function.comp] using (ProbabilityTheory.complexMGF_id_mul_I (μ := μ) y)
  simpa [hchar] using hcompReal

/-- Exponential `|x|`-integrability controls the hyperbolic cosine at
the same rate. -/
private theorem integrableCosh_of_integrableExpAbs
    (η : Measure ℝ) [IsProbabilityMeasure η] {t : ℝ} (ht : 0 < t)
    (h_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) η) :
    Integrable (fun x : ℝ ↦ Real.cosh (t * x)) η := by
  have hpos : Integrable (fun x : ℝ ↦ Real.exp (t * x)) η := by
    -- Proof comment: the positive exponential phase is pointwise dominated by `exp (t * |x|)`.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) ht.le)
  have hneg : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) η := by
    -- Proof comment: the reflected exponential phase is dominated in the same way.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hx : -x ≤ |x| := by simpa using (neg_le_abs x)
      have hmul := mul_le_mul_of_nonneg_left hx ht.le
      simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using Real.exp_le_exp.mpr hmul
  have hadd : Integrable (fun x : ℝ ↦ Real.exp (t * x) + Real.exp (-t * x)) η := hpos.add hneg
  -- Proof comment: rewrite `cosh` through its defining average of the two exponential phases.
  simpa [Real.cosh_eq] using hadd.div_const (2 : ℝ)

/-- Integrability of `cosh (t x)` controls the absolute exponential
phase at the same rate. -/
private theorem integrableExpAbs_of_integrableCosh
    (η : Measure ℝ) [IsProbabilityMeasure η] {t : ℝ}
    (ht : 0 ≤ t)
    (h_cosh : Integrable (fun x : ℝ ↦ Real.cosh (t * x)) η) :
    Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) η := by
  have htwo : Integrable (fun x : ℝ ↦ 2 * Real.cosh (t * x)) η := h_cosh.const_mul 2
  refine Integrable.mono' htwo ?_ ?_
  · fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp := Real.exp_abs_le (t * x)
    have hcosh :
        Real.exp (t * x) + Real.exp (-(t * x)) = 2 * Real.cosh (t * x) := by
      rw [Real.cosh_eq]
      ring
    simpa [abs_mul, abs_of_nonneg ht, hcosh] using hexp

/-- The even `cosh` partial sums are written directly in the
absolute-moment normal form. -/
private def coshEvenPartialSum (t : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Finset.sum (Finset.range N) fun k ↦ (t ^ (2 * k) / (2 * k).factorial) * |x| ^ (2 * k)

/-- Matching even raw moments identifies every finite even `cosh`
partial sum under the two laws. -/
private theorem coshEvenPartialSum_integral_eq_of_sameMoments
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ)
    (hμ_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ)
    (hν_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν)
    (h_moments : ∀ n : ℕ, moment id n μ = moment id n ν)
    (N : ℕ) :
    ∫ x, coshEvenPartialSum t N x ∂ν = ∫ x, coshEvenPartialSum t N x ∂μ := by
  -- Proof comment: rewrite each finite even-power coefficient as an absolute moment, then use the
  -- even raw-moment identities term by term.
  have hν_sum :
      ∫ x, coshEvenPartialSum t N x ∂ν =
        Finset.sum (Finset.range N) fun k ↦
          ∫ x, (t ^ (2 * k) / (2 * k).factorial) * |x| ^ (2 * k) ∂ν := by
    unfold coshEvenPartialSum
    exact
      integral_finsetSum _ fun k hk ↦
        (hν_moments (2 * k)).const_mul (t ^ (2 * k) / (2 * k).factorial)
  have hμ_sum :
      ∫ x, coshEvenPartialSum t N x ∂μ =
        Finset.sum (Finset.range N) fun k ↦
          ∫ x, (t ^ (2 * k) / (2 * k).factorial) * |x| ^ (2 * k) ∂μ := by
    unfold coshEvenPartialSum
    exact
      integral_finsetSum _ fun k hk ↦
        (hμ_moments (2 * k)).const_mul (t ^ (2 * k) / (2 * k).factorial)
  rw [hν_sum, hμ_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  calc
    ∫ x, (t ^ (2 * k) / (2 * k).factorial) * |x| ^ (2 * k) ∂ν =
        t ^ (2 * k) * moment (fun x : ℝ ↦ |x|) (2 * k) ν / (2 * k).factorial := by
          rw [integral_scaled_abs_pow_eq_scaled_moment ν t (2 * k)]
    _ = t ^ (2 * k) * moment id (2 * k) ν / (2 * k).factorial := by
          rw [← moment_even_eq_absMoment ν k]
    _ = t ^ (2 * k) * moment id (2 * k) μ / (2 * k).factorial := by
          rw [(h_moments (2 * k)).symm]
    _ = t ^ (2 * k) * moment (fun x : ℝ ↦ |x|) (2 * k) μ / (2 * k).factorial := by
          rw [← moment_even_eq_absMoment μ k]
    _ = ∫ x, (t ^ (2 * k) / (2 * k).factorial) * |x| ^ (2 * k) ∂μ := by
          rw [integral_scaled_abs_pow_eq_scaled_moment μ t (2 * k)]

/-- Equality of all moments transfers finiteness of the `cosh`
lower integral at a fixed positive rate. -/
private theorem lintegral_cosh_lt_top_of_sameMoments
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (h_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ)
    (hν_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν)
    (h_moments : ∀ n : ℕ, moment id n μ = moment id n ν) :
    ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂ν < ⊤ := by
  -- Route correction: keep the proof in the finite abs-power normal form and only pass to
  -- `lintegral` after the finite integral identities are established.
  have hμ_pos : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := by
    -- Proof comment: the positive exponential phase is pointwise dominated by `exp (t * |x|)`.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) ht.le)
  have hμ_neg : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) μ := by
    -- Proof comment: the reflected exponential phase is dominated in the same way.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hx : -x ≤ |x| := by simpa using (neg_le_abs x)
      have hmul := mul_le_mul_of_nonneg_left hx ht.le
      simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using Real.exp_le_exp.mpr hmul
  have hμ_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ := by
    -- Proof comment: the source exponential moment supplies all absolute moments of `μ`.
    intro n
    simpa using
      (ProbabilityTheory.integrable_pow_abs_of_integrable_exp_mul
        (μ := μ) (X := id) (t := t) ht.ne' hμ_pos hμ_neg n)
  have hμ_cosh : Integrable (fun x : ℝ ↦ Real.cosh (t * x)) μ :=
    integrableCosh_of_integrableExpAbs μ ht h_exp
  have hμ_cosh_nonneg :
      0 ≤ᵐ[μ] fun x : ℝ ↦ Real.cosh (t * x) := by
    filter_upwards with x
    positivity
  have hμ_cosh_lintegral :
      ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂μ < ⊤ := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hμ_cosh hμ_cosh_nonneg]
    exact ENNReal.ofReal_lt_top
  have hpartial_meas :
      ∀ N : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal (coshEvenPartialSum t N x)) ν := by
    intro N
    refine (Measurable.ennreal_ofReal ?_).aemeasurable
    unfold coshEvenPartialSum
    fun_prop
  have hpartial_tendsto :
      ∀ x : ℝ, Tendsto (fun N : ℕ ↦ ENNReal.ofReal (coshEvenPartialSum t N x)) atTop
        (𝓝 (ENNReal.ofReal (Real.cosh (t * x)))) := by
    intro x
    have hsum :
        HasSum (fun k : ℕ ↦ (t * x) ^ (2 * k) / (2 * k).factorial) (Real.cosh (t * x)) :=
      Real.hasSum_cosh (t * x)
    have hpartial_eq :
        ∀ N : ℕ,
          coshEvenPartialSum t N x =
            Finset.sum (Finset.range N) fun k ↦ (t * x) ^ (2 * k) / (2 * k).factorial := by
      intro N
      unfold coshEvenPartialSum
      refine Finset.sum_congr rfl ?_
      intro k hk
      have habs : |x| ^ (2 * k) = x ^ (2 * k) := by
        simpa [pow_mul] using congrArg (fun y : ℝ ↦ y ^ k) (sq_abs x)
      have hfac : (((2 * k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      rw [habs, mul_pow]
      field_simp [hfac]
    have hpartial_real :
        Tendsto
          (fun N : ℕ ↦
            Finset.sum (Finset.range N) fun k ↦ (t * x) ^ (2 * k) / (2 * k).factorial)
          atTop
          (𝓝 (Real.cosh (t * x))) :=
      hsum.tendsto_sum_nat
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact hpartial_real.congr' <| Filter.Eventually.of_forall fun N ↦ by rw [← hpartial_eq N]
  have hpartial_mono :
      ∀ᵐ x ∂ν, Monotone fun N : ℕ ↦ ENNReal.ofReal (coshEvenPartialSum t N x) := by
    filter_upwards with x
    intro N M hNM
    refine ENNReal.ofReal_le_ofReal ?_
    unfold coshEvenPartialSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hNM) ?_
    intro k hk hnot
    refine mul_nonneg ?_ ?_
    · exact div_nonneg (pow_nonneg ht.le _) (by positivity)
    · exact pow_nonneg (abs_nonneg x) _
  have hpartial_lintegral_tendsto :
      Tendsto (fun N : ℕ ↦ ∫⁻ x, ENNReal.ofReal (coshEvenPartialSum t N x) ∂ν) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂ν)) := by
    refine MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
      hpartial_meas hpartial_mono ?_
    filter_upwards with x
    exact hpartial_tendsto x
  have hpartial_bound :
      ∀ N : ℕ,
        ∫⁻ x, ENNReal.ofReal (coshEvenPartialSum t N x) ∂ν ≤
          ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂μ := by
    intro N
    have hpartial_nonneg_ν :
        0 ≤ᵐ[ν] fun x : ℝ ↦ coshEvenPartialSum t N x := by
      filter_upwards with x
      unfold coshEvenPartialSum
      exact Finset.sum_nonneg fun k hk ↦
        mul_nonneg
          (div_nonneg (pow_nonneg ht.le _) (by positivity))
          (pow_nonneg (abs_nonneg x) _)
    have hpartial_nonneg_μ :
        0 ≤ᵐ[μ] fun x : ℝ ↦ coshEvenPartialSum t N x := by
      filter_upwards with x
      unfold coshEvenPartialSum
      exact Finset.sum_nonneg fun k hk ↦
        mul_nonneg
          (div_nonneg (pow_nonneg ht.le _) (by positivity))
          (pow_nonneg (abs_nonneg x) _)
    have hpartial_int_ν :
        Integrable (fun x : ℝ ↦ coshEvenPartialSum t N x) ν := by
      unfold coshEvenPartialSum
      refine integrable_finsetSum (Finset.range N) ?_
      intro k hk
      exact (hν_moments (2 * k)).const_mul (t ^ (2 * k) / (2 * k).factorial)
    have hpartial_int_μ :
        Integrable (fun x : ℝ ↦ coshEvenPartialSum t N x) μ := by
      unfold coshEvenPartialSum
      refine integrable_finsetSum (Finset.range N) ?_
      intro k hk
      exact (hμ_moments (2 * k)).const_mul (t ^ (2 * k) / (2 * k).factorial)
    have hle_pointwise :
        ∀ x : ℝ, coshEvenPartialSum t N x ≤ Real.cosh (t * x) := by
      intro x
      have hsum :
          HasSum (fun k : ℕ ↦ (t * x) ^ (2 * k) / (2 * k).factorial) (Real.cosh (t * x)) :=
        Real.hasSum_cosh (t * x)
      have hpartial_eq :
          coshEvenPartialSum t N x =
            Finset.sum (Finset.range N) fun k ↦ (t * x) ^ (2 * k) / (2 * k).factorial := by
        unfold coshEvenPartialSum
        refine Finset.sum_congr rfl ?_
        intro k hk
        have habs : |x| ^ (2 * k) = x ^ (2 * k) := by
          simpa [pow_mul] using congrArg (fun y : ℝ ↦ y ^ k) (sq_abs x)
        have hfac : (((2 * k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
        rw [habs, mul_pow]
        field_simp [hfac]
      rw [hpartial_eq]
      calc
        Finset.sum (Finset.range N) (fun k ↦ (t * x) ^ (2 * k) / (2 * k).factorial) ≤
            ∑' k : ℕ, (t * x) ^ (2 * k) / (2 * k).factorial := by
              exact hsum.summable.sum_le_tsum _ fun k hk ↦ by
                refine div_nonneg ?_ (by positivity)
                rw [pow_mul]
                exact pow_nonneg (sq_nonneg (t * x)) k
        _ = Real.cosh (t * x) := by
              simpa using hsum.tsum_eq
    calc
      ∫⁻ x, ENNReal.ofReal (coshEvenPartialSum t N x) ∂ν =
          ENNReal.ofReal (∫ x, coshEvenPartialSum t N x ∂ν) := by
            exact
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hpartial_int_ν
                hpartial_nonneg_ν).symm
      _ = ENNReal.ofReal (∫ x, coshEvenPartialSum t N x ∂μ) := by
            rw [coshEvenPartialSum_integral_eq_of_sameMoments
              μ ν t hμ_moments hν_moments h_moments N]
      _ = ∫⁻ x, ENNReal.ofReal (coshEvenPartialSum t N x) ∂μ := by
            exact
              MeasureTheory.ofReal_integral_eq_lintegral_ofReal hpartial_int_μ
                hpartial_nonneg_μ
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂μ := by
            refine MeasureTheory.lintegral_mono fun x ↦ ?_
            exact ENNReal.ofReal_le_ofReal (hle_pointwise x)
  have hlimit_le :
      ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂ν ≤
        ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂μ := by
    exact le_of_tendsto hpartial_lintegral_tendsto (Eventually.of_forall hpartial_bound)
  exact lt_of_le_of_lt hlimit_le hμ_cosh_lintegral

/-- A probability law with finite absolute moments and the same raw moments as a law
with a positive absolute exponential moment has an absolute exponential moment at some
positive rate. -/
private theorem comparisonIntegrableExpAbs_of_sameMoments
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (h_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ)
    (hν_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν)
    (h_moments : ∀ n : ℕ, moment id n μ = moment id n ν) :
    ∃ s : ℝ, 0 < s ∧ Integrable (fun x : ℝ ↦ Real.exp (s * |x|)) ν := by
  -- Proof comment: first transfer finiteness of the `cosh` lower integral at the same rate, then
  -- convert that `cosh` integrability back to the absolute exponential phase.
  have h_cosh_lintegral :
      ∫⁻ x, ENNReal.ofReal (Real.cosh (t * x)) ∂ν < ⊤ :=
    lintegral_cosh_lt_top_of_sameMoments μ ν ht h_exp hν_moments h_moments
  have h_cosh_nonneg :
      0 ≤ᵐ[ν] fun x : ℝ ↦ Real.cosh (t * x) := by
    filter_upwards with x
    positivity
  have h_cosh_int : Integrable (fun x : ℝ ↦ Real.cosh (t * x)) ν := by
    exact
      (lintegral_ofReal_ne_top_iff_integrable
        (by fun_prop) h_cosh_nonneg).1 (ne_of_lt h_cosh_lintegral)
  exact ⟨t, ht, integrableExpAbs_of_integrableCosh ν ht.le h_cosh_int⟩

/-- Inside the interval `(-t,t)`, exponential
integrability at rate `t` dominates the smaller absolute phase `exp |h x|`. -/
private theorem integrableExpAbs_of_mem_Ioo
    (η : Measure ℝ) [IsProbabilityMeasure η] {t h : ℝ} (ht : 0 < t)
    (hh : h ∈ Set.Ioo (-t) t)
    (h_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) η) :
    Integrable (fun x : ℝ ↦ Real.exp |h * x|) η := by
  have ht_pos : Integrable (fun x : ℝ ↦ Real.exp (t * x)) η := by
    -- Proof comment: the positive phase is pointwise dominated by the absolute-value exponential.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) ht.le)
  have ht_neg : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) η := by
    -- Proof comment: the negative phase is dominated in the same way, using `-x ≤ |x|`.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hx : -x ≤ |x| := by simpa using (neg_le_abs x)
      have hmul := mul_le_mul_of_nonneg_left hx ht.le
      simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using Real.exp_le_exp.mpr hmul
  have hh_abs : |h| ≤ |t| := by
    have hht : |h| < t := by
      rw [abs_lt]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simpa [abs_of_pos ht] using le_of_lt hht
  have hh_pos : Integrable (fun x : ℝ ↦ Real.exp (h * x)) η :=
    ProbabilityTheory.integrable_exp_mul_of_abs_le (μ := η) (X := id) ht_pos ht_neg hh_abs
  have hh_neg : Integrable (fun x : ℝ ↦ Real.exp (-h * x)) η := by
    refine ProbabilityTheory.integrable_exp_mul_of_abs_le (μ := η) (X := id) ht_pos ht_neg ?_
    simpa [abs_neg] using hh_abs
  -- Proof comment: combine the two one-sided phases to recover the absolute-value exponential.
  simpa [abs_mul] using
    (ProbabilityTheory.integrable_exp_abs_mul_abs (μ := η) (X := id) (t := h) hh_pos hh_neg)

/-- The characteristic-function Taylor partial sums about zero at real increment `h`,
with coefficients given by complex power integrals. -/
private def charFunMomentPartialSum (h : ℝ) (η : Measure ℝ) (n : ℕ) : ℂ :=
  Finset.sum (Finset.range n) fun k ↦
    (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
      ∫ x, (x : ℂ) ^ k ∂η

/-- If two probability laws have the same raw moments and both admit
an exponential `|x|`-moment at the same rate, then their characteristic functions agree on the
corresponding open interval around `0`. -/
private theorem charFun_eqOn_Ioo_of_sameMoments_and_integrableExpAbs
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (hμ_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ)
    (hν_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) ν)
    (hν_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) ν)
    (h_moments : ∀ n : ℕ, moment id n μ = moment id n ν) :
    Set.EqOn (charFun μ) (charFun ν) (Set.Ioo (-t) t) := by
  intro h hh
  by_cases hh0 : h = 0
  · -- Proof comment: both characteristic functions take the value `1` at the origin.
    have hμ_zero : charFun μ 0 = 1 := by
      simpa using (MeasureTheory.charFun_zero μ)
    have hν_zero : charFun ν 0 = 1 := by
      simpa using (MeasureTheory.charFun_zero ν)
    simpa [hh0] using hμ_zero.trans hν_zero.symm
  have hμ_exp_h : Integrable (fun x : ℝ ↦ Real.exp |h * x|) μ :=
    integrableExpAbs_of_mem_Ioo μ ht hh hμ_exp
  have hν_exp_h : Integrable (fun x : ℝ ↦ Real.exp |h * x|) ν :=
    integrableExpAbs_of_mem_Ioo ν ht hh hν_exp
  have hμ_pos_h : Integrable (fun x : ℝ ↦ Real.exp (h * x)) μ := by
    -- Proof comment: `exp (h x)` is dominated by the absolute phase `exp |h x|`.
    refine Integrable.mono' hμ_exp_h ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_abs_self (h * x))
  have hμ_neg_h : Integrable (fun x : ℝ ↦ Real.exp (-h * x)) μ := by
    -- Proof comment: the same domination handles the reflected phase.
    refine Integrable.mono' hμ_exp_h ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      simpa [neg_mul] using Real.exp_le_exp.mpr (le_abs_self (-(h * x)))
  have hμ_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ := by
    -- Proof comment: one nontrivial local exponential moment gives all absolute moments of `μ`.
    intro n
    simpa using
      (ProbabilityTheory.integrable_pow_abs_of_integrable_exp_mul
        (μ := μ) (X := id) (t := h) hh0 hμ_pos_h hμ_neg_h n)
  have hpartial_eq : ∀ n : ℕ, charFunMomentPartialSum h μ n = charFunMomentPartialSum h ν n := by
    intro n
    -- Proof comment: at center `0`, each Taylor coefficient is exactly the corresponding raw
    -- moment, so the two finite partial sums match term by term.
    unfold charFunMomentPartialSum
    refine Finset.sum_congr rfl ?_
    intro k hk
    congr 1
    calc
      ∫ x, (x : ℂ) ^ k ∂μ = (moment id k μ : ℂ) := by
        exact complexIntegral_pow_eq_moment μ k (hμ_moments k)
      _ = (moment id k ν : ℂ) := by
        exact congrArg (fun r : ℝ ↦ (r : ℂ)) (h_moments k)
      _ = ∫ x, (x : ℂ) ^ k ∂ν := by
        symm
        exact complexIntegral_pow_eq_moment ν k (hν_moments k)
  have hμ_tend :
      Filter.Tendsto (charFunMomentPartialSum h μ) Filter.atTop (𝓝 (charFun μ h)) := by
    unfold charFunMomentPartialSum
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, zero_add] using
      (MeasureTheory.tendsto_charFun_taylor_sum_of_integrable_exp_abs (μ := μ) 0 h hμ_exp_h)
  have hseq : charFunMomentPartialSum h μ = charFunMomentPartialSum h ν := by
    funext n
    exact hpartial_eq n
  have hν_tend :
      Filter.Tendsto (charFunMomentPartialSum h μ) Filter.atTop (𝓝 (charFun ν h)) := by
    rw [hseq]
    unfold charFunMomentPartialSum
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, zero_add] using
      (MeasureTheory.tendsto_charFun_taylor_sum_of_integrable_exp_abs (μ := ν) 0 h hν_exp_h)
  -- Proof comment: the shared Taylor partial sums have a unique limit in `ℂ`.
  exact tendsto_nhds_unique hμ_tend hν_tend

/-- A real probability law with an absolute exponential moment at a positive rate has a
real-analytic characteristic function on all of `ℝ` and is determined by its moments. -/
theorem method_of_moments_of_integrable_exp_abs (μ : Measure ℝ) [hμ_prob : IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (h_exp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ) :
    AnalyticOn ℝ (charFun μ) Set.univ ∧ Measure.IsMomentDeterminate μ := by
  -- Route correction: the analytic half is already stable via the complex-mgf strip. The remaining
  -- work is the comparison-law transfer of a smaller exponential `|x|`-moment.
  refine ⟨analyticOn_charFun_of_integrableExpAbs μ ht h_exp, ?_⟩
  have hμ_pos : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := by
    -- Proof comment: the positive exponential phase is dominated by the absolute-value phase.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) ht.le)
  have hμ_neg : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) μ := by
    -- Proof comment: the reflected phase is dominated in the same way.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      have hx : -x ≤ |x| := by simpa using (neg_le_abs x)
      have hmul := mul_le_mul_of_nonneg_left hx ht.le
      simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using Real.exp_le_exp.mpr hmul
  have hμ_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ := by
    -- Proof comment: one nontrivial exponential `|x|`-moment yields all absolute moments.
    intro n
    simpa using
      (ProbabilityTheory.integrable_pow_abs_of_integrable_exp_mul
        (μ := μ) (X := id) (t := t) ht.ne' hμ_pos hμ_neg n)
  refine ⟨inferInstance, hμ_moments, ?_⟩
  intro ν hν_prob hν_moments h_moments
  rcases
      @comparisonIntegrableExpAbs_of_sameMoments μ ν hμ_prob hν_prob t ht h_exp hν_moments
        h_moments with
    ⟨s, hs, hν_exp_s⟩
  let r : ℝ := min t s
  have hr : 0 < r := lt_min ht hs
  have hμ_exp_r : Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ := by
    -- Proof comment: shrink the original exponential rate from `t` to the common interval radius
    -- `r = min t s`.
    refine Integrable.mono' h_exp ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg x))
  have hν_exp_r : Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ν := by
    -- Proof comment: the transferred exponential moment also dominates all smaller rates.
    refine Integrable.mono' hν_exp_s ?_ ?_
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg x))
  have hchar_local :
      Set.EqOn (charFun μ) (charFun ν) (Set.Ioo (-r) r) :=
    @charFun_eqOn_Ioo_of_sameMoments_and_integrableExpAbs
      μ ν hμ_prob hν_prob r hr hμ_exp_r hν_exp_r hν_moments h_moments
  have hμ_analyticNhd : AnalyticOnNhd ℝ (charFun μ) Set.univ := by
    exact
      (isOpen_univ.analyticOn_iff_analyticOnNhd).1
        (analyticOn_charFun_of_integrableExpAbs μ ht h_exp)
  have hν_analyticNhd : AnalyticOnNhd ℝ (charFun ν) Set.univ := by
    exact
      (isOpen_univ.analyticOn_iff_analyticOnNhd).1
        (@analyticOn_charFun_of_integrableExpAbs ν hν_prob r hr hν_exp_r)
  have hfreq :
      ∃ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), charFun μ x = charFun ν x := by
    have hIoo : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-r) r :=
      mem_nhdsWithin_of_mem_nhds <| isOpen_Ioo.mem_nhds <| by constructor <;> linarith
    have hEq :
        ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), charFun μ x = charFun ν x := by
      filter_upwards [hIoo] with x hx
      exact hchar_local hx
    exact Filter.Eventually.frequently hEq
  have hchar_global : Set.EqOn (charFun μ) (charFun ν) Set.univ := by
    -- Proof comment: equality on a punctured neighborhood of the origin extends to all of `ℝ`
    -- because both characteristic functions are real-analytic everywhere.
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hμ_analyticNhd hν_analyticNhd
      isPreconnected_univ (z₀ := (0 : ℝ)) ?_ hfreq
    simp
  -- Proof comment: global equality of characteristic functions identifies the two probability
  -- measures.
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [@IsProbabilityMeasure.measure_univ ℝ _ ν hν_prob]
    exact ENNReal.one_lt_top⟩
  exact @Measure.ext_of_charFun ℝ _ μ ν _ _ _ _ _ inferInstance hν_fin <| funext fun x ↦ by
    simpa using hchar_global (by simp : x ∈ Set.univ)

/-- If a probability law on `ℝ` has finite absolute moments of every order and
the nth roots of those absolute moments divided by the order converge to a finite limit, then its
characteristic function is analytic on `ℝ` and the law is determined by its moments among
probability laws with genuinely finite absolute moments of every order. -/
-- Proof sketch: use the moment-growth hypothesis to obtain a nontrivial analytic neighborhood for
-- the complex moment-generating function, identify the characteristic function on the imaginary
-- axis, and then apply analytic continuation together with `Measure.ext_of_charFun` to recover the
-- law from its moments.
theorem analyticOn_charFun_and_isMomentDeterminate_of_rootLimit
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Measure.HasFiniteAbsoluteMomentRootLimit μ) :
    AnalyticOn ℝ (charFun μ) Set.univ ∧ Measure.IsMomentDeterminate μ := by
  -- Proof comment: once the root-limit hypothesis yields one positive exponential `|x|`-moment,
  -- the exponential-moment version of the theorem applies directly.
  rcases Measure.HasFiniteAbsoluteMomentRootLimit.exists_integrable_exp_abs μ hμ with ⟨t, ht, h_exp⟩
  exact method_of_moments_of_integrable_exp_abs μ ht h_exp

end MeasureTheory

namespace ProbabilityTheory

/-- If a measurable real random variable under a probability measure has finite absolute moments
and its normalized absolute-moment roots converge, then the characteristic function of its law
is analytic on `ℝ` and the law is moment determinate. -/
theorem analyticOn_charFun_map_and_isMomentDeterminate_of_rootLimit
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasFiniteAbsoluteMomentRootLimit P X) :
    AnalyticOn ℝ (charFun (P.map X)) Set.univ ∧ IsMomentDeterminate P X := by
  rcases hX with ⟨hX, hPX⟩
  have h := @analyticOn_charFun_and_isMomentDeterminate_of_rootLimit
    (P.map X) (Measure.isProbabilityMeasure_map hX.aemeasurable) hPX
  exact ⟨h.1, hX, h.2⟩

/-- If a measurable real random variable `X` under a probability measure has an absolute
exponential moment at a positive rate, the characteristic function of its law is analytic
on `ℝ` and the law is moment determinate. -/
theorem method_of_moments_of_integrable_exp_abs_map (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) {t : ℝ} (ht : 0 < t)
    (h_exp : Integrable (fun ω ↦ Real.exp (t * |X ω|)) P) :
    AnalyticOn ℝ (charFun (P.map X)) Set.univ ∧ IsMomentDeterminate P X := by
  have h_exp_map : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) (P.map X) := by
    simpa [Function.comp] using
      (integrable_map_measure
        (by
          fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * |x|)) (P.map X))
        hX.aemeasurable).2 h_exp
  have h := @method_of_moments_of_integrable_exp_abs
    (P.map X) (Measure.isProbabilityMeasure_map hX.aemeasurable) t ht h_exp_map
  exact ⟨h.1, hX, h.2⟩

/-- A measurable real random variable `X` with bounded range has a finite absolute exponential
moment at every nonnegative rate `t` under a probability measure. If `[a, b]` contains its range,
then `|X|` is bounded by `max |a| |b|` and `exp (t * |X|)` is bounded by
`exp (t * max |a| |b|)`. -/
private theorem integrable_exp_mul_abs_of_isBounded_range
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX_bdd : Bornology.IsBounded (Set.range X)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (t * |X ω|)) μ := by
  let a : ℝ := sInf (Set.range X)
  let b : ℝ := sSup (Set.range X)
  have hX_mem : ∀ ω, X ω ∈ Set.Icc a b := fun ω ↦
    hX_bdd.subset_Icc_sInf_sSup ⟨ω, rfl⟩
  have hX_abs : Measurable (fun ω ↦ |X ω|) := by
    rw [show (fun ω ↦ |X ω|) = (fun ω ↦ ‖X ω‖) from
      funext fun ω ↦ (Real.norm_eq_abs (X ω)).symm]
    exact hX.norm
  refine Integrable.of_bound
    (hX_abs.const_mul t).exp.aestronglyMeasurable
    (Real.exp (t * max |a| |b|)) <|
    Filter.Eventually.of_forall fun ω ↦ ?_
  have h_abs : |X ω| ≤ max |a| |b| := abs_le_max_abs_abs (hX_mem ω).1 (hX_mem ω).2
  have h_mul : t * |X ω| ≤ t * max |a| |b| := mul_le_mul_of_nonneg_left h_abs ht
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using Real.exp_le_exp.mpr h_mul

/-- A measurable real random variable under a probability measure is determined by its
moments among measurable real random variables if its range is bounded. -/
theorem isMomentDeterminate_of_isBounded_range
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX_bdd : Bornology.IsBounded (Set.range X)) :
    IsMomentDeterminate μ X :=
  (method_of_moments_of_integrable_exp_abs_map μ X hX zero_lt_one
    (integrable_exp_mul_abs_of_isBounded_range μ hX hX_bdd zero_le_one)).2

/-- A measurable real random variable with bounded range under a probability measure has the
same distribution as a measurable real random variable under a possibly different probability
measure if the latter has finite absolute moments of all orders and their raw moments agree
at every order. -/
theorem identDistrib_of_forall_moment_eq_of_isBounded_range
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_bdd : Bornology.IsBounded (Set.range X))
    (hY_moments : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) ν)
    (h_moments : ∀ n : ℕ, moment X n μ = moment Y n ν) :
    IdentDistrib X Y μ ν := by
  let hX_det : IsMomentDeterminate μ X := isMomentDeterminate_of_isBounded_range μ hX hX_bdd
  exact
    { aemeasurable_fst := hX.aemeasurable
      aemeasurable_snd := hY.aemeasurable
      map_eq := hX_det.map_eq ν Y hY hY_moments h_moments }

/-- A real random variable with finite absolute moments and bounded normalized absolute-moment
roots is moment determinate under a probability measure. -/
theorem isMomentDeterminate_of_rootLimsup
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasFiniteAbsoluteMomentRootLimsup P X) :
    IsMomentDeterminate P X := by
  have hX_meas : Measurable X := hX.1
  -- Proof comment: once the auxiliary exponential-moment bridge is available, the owner-level
  -- method-of-moments theorem applies directly to the law of `X`.
  rcases HasFiniteAbsoluteMomentRootLimsup.exists_integrable_exp_abs P hX with ⟨t, ht, h_exp⟩
  exact (method_of_moments_of_integrable_exp_abs_map P X hX_meas ht h_exp).2

/-- If all conditioned moments of `X` on a positive event `A`
agree with the original moments, then conditioning on `A` does not change the law of `X`. -/
theorem map_cond_eq_of_weighted_moments
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hX_det : IsMomentDeterminate P X)
    (hX_moments : ∀ n : ℕ, Integrable (fun ω ↦ |X ω| ^ n) P)
    {A : Set Ω} (hA : MeasurableSet A) (hPA : P A ≠ 0)
    (hWeighted :
      ∀ n : ℕ, ∫ ω in A, X ω ^ n ∂P = moment X n P * (P A).toReal) :
    (P[|A]).map X = P.map X := by
  have hCond : IsProbabilityMeasure (P[|A]) := ProbabilityTheory.cond_isProbabilityMeasure hPA
  have hX_meas : Measurable X := hX_det.1
  have hmap : P.map X = (P[|A]).map X := by
    refine @IsMomentDeterminate.map_eq _ _ P X hX_det _ _ (P[|A]) hCond X hX_meas ?_ ?_
    · intro n
      -- Proof comment: the conditioned measure is a finite scalar multiple of `P.restrict A`, so
      -- absolute-moment integrability descends from `P`.
      have hRestrict : Integrable (fun ω ↦ |X ω| ^ n) (P.restrict A) := (hX_moments n).restrict
      simpa [ProbabilityTheory.cond] using
        hRestrict.smul_measure (by simpa using ENNReal.inv_ne_top.2 hPA)
    · intro n
      have hPA_toReal : (P A).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.2 ⟨hPA, measure_ne_top P A⟩
      -- Proof comment: rewrite the conditioned moment through `cond = (P A)⁻¹ • P.restrict A`,
      -- insert the weighted-moment hypothesis, and cancel the normalizing factor.
      have hCondMoment : moment X n (P[|A]) = moment X n P := by
        rw [moment, ProbabilityTheory.cond, MeasureTheory.integral_smul_measure, smul_eq_mul]
        change ((P A)⁻¹).toReal * ∫ ω in A, X ω ^ n ∂P = moment X n P
        rw [hWeighted n, ENNReal.toReal_inv]
        calc
          ((P A).toReal)⁻¹ * (moment X n P * (P A).toReal)
              = moment X n P * (((P A).toReal)⁻¹ * (P A).toReal) := by ring
          _ = moment X n P * 1 := by rw [inv_mul_cancel₀ hPA_toReal]
          _ = moment X n P := by ring
      exact hCondMoment.symm
  exact hmap.symm

end ProbabilityTheory
