/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.GeneratingFunction.Geometric
public import ReasLib.Probability.Moments.Laplace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of critical geometric branching

The generation-size Laplace transform is obtained by iterating the geometric
offspring generating function and raising the result to the initial population
size. Its analyticity at zero yields raw moments from signed derivatives.
The module computes raw and central moments through order six, with mean
`i` and variance `2 * i * n` in generation `n` from `i` initial individuals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped ProbabilityTheory Topology ENNReal

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The Laplace transform of the generation-size variable `Z_n` in the critical geometric
branching process started from `i`. -/
@[expose]
noncomputable def criticalGeometricBranchingLaplaceTransform (n i : ℕ) : ℝ → ℝ :=
  fun t ↦
    ((((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) (Real.exp (-t))) ^ i)

/-- Evaluating `criticalGeometricBranchingLaplaceTransform` expands to the explicit iterate of the
critical geometric offspring pgf. -/
theorem criticalGeometricBranchingLaplaceTransform_apply (n i : ℕ) (t : ℝ) :
    criticalGeometricBranchingLaplaceTransform n i t =
      ((((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n])
        (Real.exp (-t))) ^ i) :=
  rfl

/-- The generation-size variable `Z_n` has the Laplace transform of the critical
geometric branching process started from `i` under the probability law `P`. -/
@[expose]
def HasCriticalGeometricBranchingLaplaceTransform
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) (i n : ℕ) : Prop :=
  ∀ t : ℝ,
    0 ≤ t →
      ∫ ω, Real.exp (-(t * (Z n ω : ℝ))) ∂(P : Measure Ω) =
        criticalGeometricBranchingLaplaceTransform n i t

/-- Unfolding `HasCriticalGeometricBranchingLaplaceTransform` gives the explicit Laplace-transform
identity. -/
theorem hasCriticalGeometricBranchingLaplaceTransform_iff
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) (i n : ℕ) :
    HasCriticalGeometricBranchingLaplaceTransform P Z i n ↔
      ∀ t : ℝ,
        0 ≤ t →
          ∫ ω, Real.exp (-(t * (Z n ω : ℝ))) ∂(P : Measure Ω) =
            criticalGeometricBranchingLaplaceTransform n i t :=
  Iff.rfl

/-- In positive generations, the branching Laplace transform on the nonnegative half-line
is the initial-population power of the fractional-linear iterate evaluated at `exp (-t)`. -/
lemma criticalGeometricBranchingLaplaceTransform_eq_explicit_of_nonneg
    {n i : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    criticalGeometricBranchingLaplaceTransform n i t =
      ((((n : ℝ) - (n - 1) * Real.exp (-t)) / (n + 1 - n * Real.exp (-t))) ^ i) := by
  -- Proof comment: for `t ≥ 0`, the Laplace argument `exp (-t)` lies in `[0, 1]`, so the exact
  -- iterate formula on the unit interval applies directly.
  have hs : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    simpa using Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  rw [criticalGeometricBranchingLaplaceTransform_apply,
    criticalGeometricPgf_iterate_eq n hn (Real.exp (-t)) hs]

/-- For positive generations, the Laplace transform agrees near
`0` with the explicit fractional-linear model. -/
lemma criticalGeometricBranchingLaplaceTransform_eq_explicit_nhds_zero
    {n i : ℕ} (hn : 1 ≤ n) :
    criticalGeometricBranchingLaplaceTransform n i =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦
        ((((n : ℝ) - (n - 1) * Real.exp (-t)) / (n + 1 - n * Real.exp (-t))) ^ i) := by
  have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (show ContinuousAt (fun t : ℝ ↦ Real.exp (-t)) 0 by fun_prop).tendsto
  have h_iter := (criticalGeometricPgf_iterate_eq_fractionalLinear_nhds_one hn).comp_tendsto h_exp
  filter_upwards [h_iter] with t ht
  simp only [Function.comp_apply] at ht
  rw [criticalGeometricBranchingLaplaceTransform_apply, ht]

/-- The critical-geometric branching Laplace transform is analytic at the
origin. -/
lemma criticalGeometricBranchingLaplaceTransform_analyticAt_zero (n i : ℕ) :
    AnalyticAt ℝ (criticalGeometricBranchingLaplaceTransform n i) 0 := by
  -- Route correction: compose the iterate-analyticity at the fixed point `1` with
  -- `t ↦ exp (-t)` instead of proving the stronger neighborhood explicit formula first.
  have h_exp :
      AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (-t)) 0 := by
    fun_prop
  have h_inner :
      AnalyticAt ℝ
        (fun t : ℝ ↦
          ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) (Real.exp (-t)))
        0 := by
    exact (criticalGeometricPgf_iterate_analyticAt_one n).comp_of_eq h_exp (by simp)
  simpa [criticalGeometricBranchingLaplaceTransform] using! h_inner.pow i

/-- The critical-geometric branching Laplace transform has first
derivative `-i` at the origin. -/
lemma criticalGeometricBranchingLaplaceTransform_hasDerivAt_zero (n i : ℕ) :
    HasDerivAt (criticalGeometricBranchingLaplaceTransform n i) (-(i : ℝ)) 0 := by
  -- Proof comment: the iterate contributes derivative `1` at the fixed point `1`, while
  -- `t ↦ exp (-t)` contributes the sign `-1`; the outer power then multiplies by `i`.
  have h_exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
    simpa using (show HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-0) * (-1)) 0 by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).exp)
  have h_inner :
      HasDerivAt
        (fun t : ℝ ↦
          ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) (Real.exp (-t)))
        (-1) 0 := by
    simpa using!
      (criticalGeometricPgf_iterate_hasDerivAt_one n).comp_of_eq (x := (0 : ℝ)) h_exp
        (by simp)
  simpa [criticalGeometricBranchingLaplaceTransform, criticalGeometricPgf_iterate_eval_one n]
    using! h_inner.pow i

/-- For `t > 0`, the moment-generating function of `-(Z n)` is the
branching Laplace transform. -/
lemma criticalGeometricBranchingLaplaceTransform_eq_mgf_neg
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) {t : ℝ} (ht : 0 < t) :
    mgf (fun ω ↦ -((Z n ω : ℝ))) (P : Measure Ω) t =
      criticalGeometricBranchingLaplaceTransform n i t := by
  -- Proof comment: this is just the Laplace-transform identity rewritten in `mgf` form.
  simpa [ProbabilityTheory.mgf, neg_mul, mul_comm, mul_left_comm, mul_assoc]
    using h_laplace t ht.le

/-- The zeroth iterate case is the elementary exponential model
`t ↦ exp (-(t i))`. -/
theorem criticalGeometricBranchingLaplaceTransform_zero (i : ℕ) :
    criticalGeometricBranchingLaplaceTransform 0 i = fun t ↦ Real.exp (-(t * i)) := by
  ext t
  -- Proof comment: with zero iterations, only the initial-state power `exp (-t)^i` remains.
  simp [criticalGeometricBranchingLaplaceTransform]
  simpa [mul_comm, mul_left_comm, mul_assoc] using (Real.exp_nat_mul (-t) i).symm

/-- The explicit branching Laplace transform is strictly positive for
every positive Laplace parameter. -/
lemma criticalGeometricBranchingLaplaceTransform_pos_of_pos {n i : ℕ} {t : ℝ} (ht : 0 < t) :
    0 < criticalGeometricBranchingLaplaceTransform n i t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [criticalGeometricBranchingLaplaceTransform_zero]
    exact Real.exp_pos _
  · have hn : 1 ≤ n := Nat.succ_le_of_lt hn_pos
    rw [criticalGeometricBranchingLaplaceTransform_eq_explicit_of_nonneg hn ht.le]
    have hexp_lt_one : Real.exp (-t) < 1 := by
      simpa using Real.exp_lt_one_iff.mpr (by linarith : -t < 0)
    have hden : 0 < (n + 1 : ℝ) - n * Real.exp (-t) := by
      have hn_nonneg : (0 : ℝ) ≤ n := by
        exact_mod_cast Nat.zero_le n
      nlinarith
    have hnum : 0 < (n : ℝ) - ((n : ℝ) - 1) * Real.exp (-t) := by
      have hn_cast : (1 : ℝ) ≤ n := by
        exact_mod_cast hn
      nlinarith
    simpa [Nat.cast_sub hn] using pow_pos (div_pos hnum hden) i

/-- The Laplace-transform identity forces
`ω ↦ (Z n ω : ℝ)` to be almost-everywhere measurable. -/
lemma criticalGeometricBranching_aemeasurable
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    AEMeasurable (fun ω ↦ (Z n ω : ℝ)) (P : Measure Ω) := by
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  let μ : Measure Ω := (P : Measure Ω)
  have hExp_int : Integrable (fun ω ↦ Real.exp (-(X ω))) μ := by
    -- Proof comment: the Laplace-transform identity at `t = 1` gives a nonzero integral, hence an
    -- integrable exponential representative.
    apply Integrable.of_integral_ne_zero
    have hmgf :
        mgf (-X) μ 1 = criticalGeometricBranchingLaplaceTransform n i 1 := by
      simpa [X, μ] using!
        criticalGeometricBranchingLaplaceTransform_eq_mgf_neg P Z h_laplace zero_lt_one
    have hnonzero : mgf (-X) μ 1 ≠ 0 := by
      rw [hmgf]
      exact ne_of_gt (criticalGeometricBranchingLaplaceTransform_pos_of_pos (n := n) (i := i)
        zero_lt_one)
    simpa [ProbabilityTheory.mgf, X, μ] using hnonzero
  have hExp_ae : AEMeasurable (fun ω ↦ Real.exp (-(X ω))) μ :=
    hExp_int.aestronglyMeasurable.aemeasurable
  have hlog_ae : AEMeasurable (fun ω ↦ -Real.log (Real.exp (-(X ω)))) μ :=
    (hExp_ae.log).neg
  have h_eq :
      (fun ω ↦ -Real.log (Real.exp (-(X ω)))) =ᵐ[μ] X := by
    exact Eventually.of_forall fun ω ↦ by
      simp [X]
  exact hlog_ae.congr h_eq

/-- The signed derivatives of the branching Laplace transform converge
from the right to the `ENNReal` moments of `Z_n`. -/
lemma criticalGeometricBranchingSignedIteratedDeriv_tendsto_right_zero
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) (k : ℕ) :
    Tendsto
      (fun t : ℝ ↦
        ENNReal.ofReal
          (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingLaplaceTransform n i) t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫⁻ ω, ENNReal.ofReal (((Z n ω : ℝ)) ^ k) ∂(P : Measure Ω))) := by
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  let μ : Measure Ω := (P : Measure Ω)
  have hX_ae : AEMeasurable X μ := criticalGeometricBranching_aemeasurable P Z h_laplace
  have hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω := Eventually.of_forall fun ω ↦ by
    positivity
  let Xm : Ω → ℝ := hX_ae.mk X
  have hXm_meas : Measurable Xm := hX_ae.measurable_mk
  have hX_eq_Xm : X =ᵐ[μ] Xm := hX_ae.ae_eq_mk
  have hXm_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Xm ω := by
    filter_upwards [hX_nonneg, hX_eq_Xm] with ω hω hω_eq
    simpa [hω_eq] using hω
  have h_eqOn :
      Set.EqOn (mgf (-Xm) μ) (criticalGeometricBranchingLaplaceTransform n i) (Set.Ioi (0 : ℝ)) := by
    intro r hr
    calc
      mgf (-Xm) μ r = mgf (-X) μ r := by
        rw [ProbabilityTheory.mgf, ProbabilityTheory.mgf]
        refine integral_congr_ae ?_
        filter_upwards [hX_eq_Xm] with ω hω_eq
        simp [X, Xm, hω_eq]
      _ = criticalGeometricBranchingLaplaceTransform n i r := by
        simpa [X, μ] using!
          criticalGeometricBranchingLaplaceTransform_eq_mgf_neg P Z h_laplace hr
  have h_iterEq :
      Set.EqOn (iteratedDeriv k (mgf (-Xm) μ))
        (iteratedDeriv k (criticalGeometricBranchingLaplaceTransform n i)) (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have h_open : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
    have h_within := iteratedDerivWithin_congr (n := k) (s := Set.Ioi (0 : ℝ)) h_eqOn
    calc
      iteratedDeriv k (mgf (-Xm) μ) r =
          iteratedDerivWithin k (mgf (-Xm) μ) (Set.Ioi (0 : ℝ)) r := by
            symm
            exact iteratedDerivWithin_of_isOpen (n := k) (f := mgf (-Xm) μ) h_open hr
      _ =
          iteratedDerivWithin k (criticalGeometricBranchingLaplaceTransform n i) (Set.Ioi (0 : ℝ))
            r :=
        h_within hr
      _ = iteratedDeriv k (criticalGeometricBranchingLaplaceTransform n i) r := by
            exact iteratedDerivWithin_of_isOpen
              (n := k) (f := criticalGeometricBranchingLaplaceTransform n i) h_open hr
  have h_limit_mgf :
      Tendsto
        (fun t : ℝ ↦ ENNReal.ofReal (((-1 : ℝ) ^ k) * iteratedDeriv k (mgf (-Xm) μ) t))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((Xm ω) ^ k) ∂μ)) :=
    tendsto_ofReal_signed_iteratedDeriv_laplaceTransform_right_zero hXm_meas hXm_nonneg k
  have h_eventually_eq :
      (fun t : ℝ ↦ ENNReal.ofReal (((-1 : ℝ) ^ k) * iteratedDeriv k (mgf (-Xm) μ) t)) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦
          ENNReal.ofReal
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingLaplaceTransform n i) t)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [h_iterEq ht.1]
  have h_limit_transform :
      Tendsto
        (fun t : ℝ ↦
          ENNReal.ofReal
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingLaplaceTransform n i) t))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((Xm ω) ^ k) ∂μ)) := by
    exact Filter.Tendsto.congr' h_eventually_eq h_limit_mgf
  have h_lintegral_eq :
      ∫⁻ ω, ENNReal.ofReal ((Xm ω) ^ k) ∂μ =
        ∫⁻ ω, ENNReal.ofReal ((X ω) ^ k) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hX_eq_Xm] with ω hω_eq
    simp [hω_eq]
  rw [h_lintegral_eq] at h_limit_transform
  simpa [X, μ] using h_limit_transform

/-- The `k`th moment of `Z_n` is obtained from the signed `k`th derivative at
`0` of the explicit Laplace transform
`λ ↦ ((((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) (e^{-λ}))^i)`. -/
theorem criticalGeometricBranching_moment_eq_signed_iteratedDeriv_at_zero
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) (k : ℕ) :
    moment (fun ω ↦ (Z n ω : ℝ)) k (P : Measure Ω) =
      (-1 : ℝ) ^ k * iteratedDeriv k (criticalGeometricBranchingLaplaceTransform n i) 0 := by
  exact (integrable_pow_and_moment_eq_of_analytic_laplace_model
    (fun ω ↦ (Z n ω : ℝ)) (criticalGeometricBranchingLaplaceTransform n i)
    (criticalGeometricBranching_aemeasurable P Z h_laplace)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (criticalGeometricBranchingLaplaceTransform_analyticAt_zero n i)
    (fun {_} ht ↦ criticalGeometricBranchingLaplaceTransform_eq_mgf_neg P Z h_laplace ht)
    k).2

/-- Under the critical geometric Laplace-transform identity, the first moment of `Z_n` is `i`. -/
theorem criticalGeometricBranching_first_moment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    moment (fun ω ↦ (Z n ω : ℝ)) 1 (P : Measure Ω) = i := by
  -- Proof comment: specialize the signed-derivative identity to `k = 1` and evaluate the first
  -- derivative of the explicit Laplace transform at `0`.
  rw [criticalGeometricBranching_moment_eq_signed_iteratedDeriv_at_zero P Z h_laplace 1]
  have hderiv := criticalGeometricBranchingLaplaceTransform_hasDerivAt_zero n i
  simpa [iteratedDeriv_one] using congrArg Neg.neg hderiv.deriv

/-- The fractional-linear Laplace model raised to the initial-population power. -/
private noncomputable def criticalGeometricBranchingExplicitModel (n i : ℕ) : ℝ → ℝ :=
  fun t ↦
    ((((n : ℝ) - (n - 1) * Real.exp (-t)) / (n + 1 - n * Real.exp (-t))) ^ i)

/-- The branching Laplace transform and the explicit positive-generation
model have the same iterated derivatives at the origin. -/
private lemma criticalGeometricBranching_iteratedDerivAtZero_eq_explicitModel
    {n i k : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv k (criticalGeometricBranchingLaplaceTransform n i) 0 =
      iteratedDeriv k (criticalGeometricBranchingExplicitModel n i) 0 := by
  -- Proof comment: equality on a neighborhood of `0` forces equality of all iterated derivatives
  -- there, hence also at the center.
  simpa [criticalGeometricBranchingExplicitModel] using!
    Filter.EventuallyEq.iteratedDeriv_eq k
      (criticalGeometricBranchingLaplaceTransform_eq_explicit_nhds_zero (n := n) (i := i) hn)

/-- The explicit positive-generation model is analytic at the origin. -/
private lemma criticalGeometricBranchingExplicitModel_analyticAt_zero
    {n i : ℕ} (hn : 1 ≤ n) :
    AnalyticAt ℝ (criticalGeometricBranchingExplicitModel n i) 0 := by
  -- Proof comment: transfer analyticity from the actual branching Laplace transform through the
  -- already-proved neighborhood identity at `0`.
  simpa [criticalGeometricBranchingExplicitModel] using!
    (criticalGeometricBranchingLaplaceTransform_analyticAt_zero n i).congr
      (criticalGeometricBranchingLaplaceTransform_eq_explicit_nhds_zero (n := n) (i := i) hn)

/-- Near `0`, the Möbius denominator of the explicit positive-generation
model stays nonzero. -/
private lemma criticalGeometricBranchingExplicitModel_denominator_ne_zero_nhds_zero
    {n : ℕ} (_hn : 1 ≤ n) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (n + 1 : ℝ) - n * Real.exp (-t) ≠ 0 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (n + 1 : ℝ) - n * Real.exp (-t)) 0 := by
    fun_prop
  have hzero : (n + 1 : ℝ) - n * Real.exp (-(0 : ℝ)) ≠ 0 := by
    norm_num
  exact hcont.eventually_ne hzero

/-- The base Möbius factor of the explicit positive-generation model
satisfies a quadratic differential equation. -/
private lemma criticalGeometricBranchingExplicitBase_hasDerivAt
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (hden : (n + 1 : ℝ) - n * Real.exp (-t) ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦ ((n : ℝ) - (n - 1) * Real.exp (-u)) / (n + 1 - n * Real.exp (-u)))
      (-(n : ℝ) * (n + 1) *
          (((n : ℝ) - (n - 1) * Real.exp (-t)) / (n + 1 - n * Real.exp (-t))) ^ 2 +
        (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
            (((n : ℝ) - (n - 1) * Real.exp (-t)) / (n + 1 - n * Real.exp (-t))) -
          (n : ℝ) * (n - 1 : ℕ))) t := by
  -- Proof comment: differentiate the Möbius numerator and denominator separately and apply the
  -- quotient rule at the fixed denominator value `hden`.
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg).exp
  have hnum :
      HasDerivAt
        (fun u : ℝ ↦ (n : ℝ) - ((n - 1 : ℕ) : ℝ) * Real.exp (-u))
        (((n - 1 : ℕ) : ℝ) * Real.exp (-t)) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using!
      ((hasDerivAt_const t (n : ℝ)).sub
        ((hasDerivAt_const t (((n - 1 : ℕ) : ℝ))).mul hexp))
  have hden' :
      HasDerivAt
        (fun u : ℝ ↦ (n + 1 : ℝ) - (n : ℝ) * Real.exp (-u))
        ((n : ℝ) * Real.exp (-t)) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using!
      ((hasDerivAt_const t ((n + 1 : ℝ))).sub
        ((hasDerivAt_const t ((n : ℝ))).mul hexp))
  have hdiv := hnum.div hden' hden
  -- Proof comment: once the quotient derivative is available, a single algebraic normalization
  -- turns it into the quadratic ODE form used later.
  convert! hdiv using 1
  · ext u
    simp [Nat.cast_sub hn]
  · rw [Nat.cast_sub hn]
    field_simp [hden]
    ring

/-- Positive powers of the explicit model differentiate to the linear
combination of neighboring powers that drives the moment recursion. -/
private lemma criticalGeometricBranchingExplicitModel_hasDerivAt_succ
    {n m : ℕ} (hn : 1 ≤ n) {t : ℝ} (hden : (n + 1 : ℝ) - n * Real.exp (-t) ≠ 0) :
    HasDerivAt (criticalGeometricBranchingExplicitModel n (m + 1))
      (-(((m + 1 : ℕ) : ℝ) *
          (((n : ℝ) * (n + 1) * criticalGeometricBranchingExplicitModel n (m + 2) t) -
            (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
              criticalGeometricBranchingExplicitModel n (m + 1) t) +
            ((n : ℝ) * (n - 1 : ℕ) * criticalGeometricBranchingExplicitModel n m t)))) t := by
  -- Proof comment: differentiate the `(m + 1)`st power of the Möbius base and then factor the
  -- resulting powers into the neighboring explicit models `m`, `m + 1`, and `m + 2`.
  convert! (criticalGeometricBranchingExplicitBase_hasDerivAt (n := n) hn hden).pow (m + 1)
    using 1
  set x : ℝ :=
    (((n : ℝ) - (n - 1) * Real.exp (-t)) / (n + 1 - n * Real.exp (-t)))
  -- Proof comment: after naming the common Möbius factor `x`, the target is a polynomial
  -- identity in `x`.
  change
    -(((m + 1 : ℕ) : ℝ) *
        (((n : ℝ) * (n + 1) * x ^ (m + 2)) -
          (((2 : ℝ) * (n : ℝ) ^ 2 - 1) * x ^ (m + 1)) +
          ((n : ℝ) * (n - 1 : ℕ) * x ^ m))) =
      (((m + 1 : ℕ) : ℝ) * x ^ m) *
        (-(n : ℝ) * (n + 1) * x ^ 2 + (((2 : ℝ) * (n : ℝ) ^ 2 - 1) * x - (n : ℝ) * (n - 1 : ℕ)))
  ring

/-- Near `0`, the derivative of the explicit positive-generation model is
the normalized linear combination of the neighboring explicit models. -/
private lemma criticalGeometricBranchingExplicitModel_deriv_eq_nhds_zero
    {n m : ℕ} (hn : 1 ≤ n) :
    deriv (criticalGeometricBranchingExplicitModel n (m + 1)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦
        -(((m + 1 : ℕ) : ℝ) *
          (((n : ℝ) * (n + 1) * criticalGeometricBranchingExplicitModel n (m + 2) t) -
            (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
              criticalGeometricBranchingExplicitModel n (m + 1) t) +
            ((n : ℝ) * (n - 1 : ℕ) * criticalGeometricBranchingExplicitModel n m t))) := by
  -- Proof comment: discharge the Möbius denominator side condition once on a neighborhood of `0`,
  -- then read off the derivative from the pointwise `HasDerivAt` identity.
  filter_upwards [criticalGeometricBranchingExplicitModel_denominator_ne_zero_nhds_zero (n := n) hn]
    with t hden
  exact
    (criticalGeometricBranchingExplicitModel_hasDerivAt_succ (n := n) (m := m) hn hden).deriv

/-- The explicit fractional-linear Laplace model evaluates to `1` at the origin for all indices. -/
private lemma criticalGeometricBranchingExplicitModel_eval_zero (n i : ℕ) :
    criticalGeometricBranchingExplicitModel n i 0 = 1 := by
  -- Proof comment: both Möbius numerator and denominator evaluate to `1` at `0`, so every power
  -- of the base equals `1`.
  simp [criticalGeometricBranchingExplicitModel]

/-- Exponent `0` makes the explicit Laplace model the constant
function `1`. -/
private lemma criticalGeometricBranchingExplicitModel_zero (n : ℕ) :
    criticalGeometricBranchingExplicitModel n 0 = fun _ : ℝ ↦ (1 : ℝ) := by
  -- Proof comment: raising any real-valued base to the zeroth power turns the explicit model
  -- into the constant function `1`.
  ext t
  simp [criticalGeometricBranchingExplicitModel]

/-- Every positive iterated derivative of the exponent-zero explicit
model vanishes at the origin. -/
private lemma criticalGeometricBranchingExplicitModel_zero_iteratedDeriv
    {n k : ℕ} (hk : 0 < k) :
    iteratedDeriv k (criticalGeometricBranchingExplicitModel n 0) 0 = 0 := by
  -- Proof comment: after rewriting the exponent-zero model to the constant function `1`, the
  -- general constant-function iterated-derivative formula gives the required vanishing.
  rw [criticalGeometricBranchingExplicitModel_zero]
  simpa [hk.ne'] using
    (iteratedDeriv_const (n := k) (c := (1 : ℝ)) (x := (0 : ℝ)))

/-- Rewrite the predecessor coefficient `↑(n - 1)` as `(n : ℝ) - 1` in
the explicit-model recursion. -/
private lemma criticalGeometricBranchingSuccCoefficient_realPred
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * (n - 1 : ℕ) * x = (n : ℝ) * ((n : ℝ) - (1 : ℝ)) * x := by
  -- Proof comment: the only nontrivial step is the cast normalization `↑(n - 1) = (n : ℝ) - 1`.
  rw [Nat.cast_sub hn]
  ring

/-- The zeroth-generation Laplace transform has signed derivatives
`i^k` at the origin. -/
private lemma criticalGeometricBranching_zero_signedIteratedDerivAtZero (i k : ℕ) :
    (-1 : ℝ) ^ k * iteratedDeriv k (criticalGeometricBranchingLaplaceTransform 0 i) 0 =
      (i : ℝ) ^ k := by
  -- Proof comment: the zero-generation transform is a pure exponential, so its iterated
  -- derivatives are given by the closed formula `iteratedDeriv_exp_const_mul`.
  rw [criticalGeometricBranchingLaplaceTransform_zero]
  have hfun :
      (fun t : ℝ ↦ Real.exp (-(t * i))) = fun t : ℝ ↦ Real.exp ((-(i : ℝ)) * t) := by
    ext t
    ring_nf
  rw [hfun, iteratedDeriv_exp_const_mul]
  -- Proof comment: the remaining sign is exactly `(-1)^k * (-(i : ℝ))^k = (i : ℝ)^k`.
  simp [mul_comm, ← mul_pow]

/-- The explicit positive-generation model has signed first derivative `i`
at the origin. -/
private lemma geometricBranchingModel_signedIteratedDerivAtZero_one
    {n i : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) * iteratedDeriv 1 (criticalGeometricBranchingExplicitModel n i) 0 = i := by
  -- Proof comment: transport the already-computed first derivative of the actual Laplace
  -- transform through the neighborhood equality with the explicit model.
  have hderiv := criticalGeometricBranchingLaplaceTransform_hasDerivAt_zero n i
  rw [iteratedDeriv_one]
  rw [← iteratedDeriv_one (f := criticalGeometricBranchingExplicitModel n i)]
  rw [← criticalGeometricBranching_iteratedDerivAtZero_eq_explicitModel (n := n) (i := i) (k := 1)
    hn]
  rw [iteratedDeriv_one]
  simpa using congrArg Neg.neg hderiv.deriv

/-- The signed iterated derivatives of the explicit positive-generation
model satisfy the neighboring-power recursion coming from its first-derivative identity. -/
private lemma geometricBranchingModel_signedIteratedDerivAtZero_succ
    {n m k : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) (criticalGeometricBranchingExplicitModel n (m + 1))
      0 =
      ((m + 1 : ℝ) *
        (((n : ℝ) * (n + 1) *
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 2))
              0)) -
          (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 1))
              0)) +
          ((n : ℝ) * (n - 1 : ℕ) *
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingExplicitModel n m) 0)))) := by
  -- Route correction: the pointwise derivative of the explicit model is now closed, so the
  -- remaining work is to package it into a neighborhood derivative identity at `0` and then push
  -- `iteratedDeriv` across that normalized linear combination once.
  have hcont0 : ContDiffAt ℝ k (criticalGeometricBranchingExplicitModel n m) 0 := by
    simpa using
      (criticalGeometricBranchingExplicitModel_analyticAt_zero (n := n) (i := m) hn).contDiffAt
  have hcont1 : ContDiffAt ℝ k (criticalGeometricBranchingExplicitModel n (m + 1)) 0 := by
    simpa using
      (criticalGeometricBranchingExplicitModel_analyticAt_zero (n := n) (i := m + 1) hn).contDiffAt
  have hcont2 : ContDiffAt ℝ k (criticalGeometricBranchingExplicitModel n (m + 2)) 0 := by
    simpa using
      (criticalGeometricBranchingExplicitModel_analyticAt_zero (n := n) (i := m + 2) hn).contDiffAt
  have hcont0' :
      ContDiffAt ℝ k
        (fun t ↦ (n : ℝ) * (n - 1 : ℕ) * criticalGeometricBranchingExplicitModel n m t) 0 := by
    exact (contDiffAt_const (c := ((n : ℝ) * (n - 1 : ℕ)))).mul hcont0
  have hcont1' :
      ContDiffAt ℝ k
        (fun t ↦
          (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
            criticalGeometricBranchingExplicitModel n (m + 1) t)) 0 := by
    exact (contDiffAt_const (c := (((2 : ℝ) * (n : ℝ) ^ 2 - 1)))).mul hcont1
  have hcont2' :
      ContDiffAt ℝ k
        (fun t ↦ (n : ℝ) * (n + 1) * criticalGeometricBranchingExplicitModel n (m + 2) t) 0 := by
    exact (contDiffAt_const (c := ((n : ℝ) * (n + 1)))).mul hcont2
  have hsplit :
      iteratedDeriv k
          (fun t ↦
            -(((m + 1 : ℕ) : ℝ) *
              (((n : ℝ) * (n + 1) * criticalGeometricBranchingExplicitModel n (m + 2) t) -
                (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
                  criticalGeometricBranchingExplicitModel n (m + 1) t) +
                ((n : ℝ) * (n - 1 : ℕ) * criticalGeometricBranchingExplicitModel n m t)))) 0 =
        -(((m + 1 : ℕ) : ℝ) *
          ((((n : ℝ) * (n + 1) *
                iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 2)) 0) -
              (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
                iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 1)) 0)) +
            ((n : ℝ) * (n - 1 : ℕ) *
              iteratedDeriv k (criticalGeometricBranchingExplicitModel n m) 0))) := by
    -- Proof comment: once the derivative is in normalized linear-combination form, `iteratedDeriv`
    -- distributes across the sum and the constant weights.
    rw [iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_fun_add (hcont2'.sub hcont1') hcont0']
    rw [iteratedDeriv_fun_sub hcont2' hcont1']
    simp
  calc
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) (criticalGeometricBranchingExplicitModel n (m + 1))
        0 =
      (-1 : ℝ) ^ (k + 1) *
        iteratedDeriv k (deriv (criticalGeometricBranchingExplicitModel n (m + 1))) 0 := by
          rw [iteratedDeriv_succ']
    _ =
      (-1 : ℝ) ^ (k + 1) *
        iteratedDeriv k
          (fun t ↦
            -(((m + 1 : ℕ) : ℝ) *
              (((n : ℝ) * (n + 1) * criticalGeometricBranchingExplicitModel n (m + 2) t) -
                (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
                  criticalGeometricBranchingExplicitModel n (m + 1) t) +
                ((n : ℝ) * (n - 1 : ℕ) * criticalGeometricBranchingExplicitModel n m t)))) 0 := by
          rw [Filter.EventuallyEq.iteratedDeriv_eq k
            (criticalGeometricBranchingExplicitModel_deriv_eq_nhds_zero (n := n) (m := m) hn)]
    _ =
      (-1 : ℝ) ^ (k + 1) *
        (-(((m + 1 : ℕ) : ℝ) *
          ((((n : ℝ) * (n + 1) *
                iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 2)) 0) -
              (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
                iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 1)) 0)) +
            ((n : ℝ) * (n - 1 : ℕ) *
              iteratedDeriv k (criticalGeometricBranchingExplicitModel n m) 0)))) := by
          rw [hsplit]
    _ =
      ((m + 1 : ℝ) *
        (((n : ℝ) * (n + 1) *
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 2))
              0)) -
          (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingExplicitModel n (m + 1))
              0)) +
          ((n : ℝ) * (n - 1 : ℕ) *
            (((-1 : ℝ) ^ k) * iteratedDeriv k (criticalGeometricBranchingExplicitModel n m)
              0)))) := by
          rw [pow_succ]
          norm_num [Nat.cast_add, Nat.cast_one]
          ring

/-- The quadratic raw-moment polynomial in the initial population `i` and
generation `n`. -/
private abbrev criticalGeometricBranchingRawMomentPolyTwo (i n : ℝ) : ℝ :=
  2 * i * n + i ^ 2

/-- The cubic raw-moment polynomial in the initial population `i` and
generation `n`. -/
private abbrev criticalGeometricBranchingRawMomentPolyThree (i n : ℝ) : ℝ :=
  6 * i * n ^ 2 + 6 * i ^ 2 * n + i ^ 3

/-- The quartic raw-moment polynomial in the initial population `i` and
generation `n`. -/
private abbrev criticalGeometricBranchingRawMomentPolyFour (i n : ℝ) : ℝ :=
  24 * i * n ^ 3 + 36 * i ^ 2 * n ^ 2 + (12 * i ^ 3 + 2 * i) * n + i ^ 4

/-- The quintic raw-moment polynomial in the initial population `i` and
generation `n`. -/
private abbrev criticalGeometricBranchingRawMomentPolyFive (i n : ℝ) : ℝ :=
  120 * i * n ^ 4 + 240 * i ^ 2 * n ^ 3 + (120 * i ^ 3 + 30 * i) * n ^ 2 +
    (20 * i ^ 4 + 10 * i ^ 2) * n + i ^ 5

/-- The sextic raw-moment polynomial in the initial population `i` and
generation `n`. -/
private abbrev criticalGeometricBranchingRawMomentPolySix (i n : ℝ) : ℝ :=
  720 * i * n ^ 5 + 1800 * i ^ 2 * n ^ 4 + (1200 * i ^ 3 + 360 * i) * n ^ 3 +
    (300 * i ^ 4 + 240 * i ^ 2) * n ^ 2 + (30 * i ^ 5 + 30 * i ^ 3 + 2 * i) * n + i ^ 6

/-- The successor step for the quadratic raw-moment polynomial matches
the explicit-model derivative recursion. -/
private lemma criticalGeometricBranchingSecondMomentPolySucc
    {n m : ℕ} (hn : 1 ≤ n) :
    (m + 1 : ℝ) *
        ((((n : ℝ) * (n + 1) * (m + 2 : ℝ)) -
              (((2 : ℝ) * (n : ℝ) ^ 2 - 1) * (m + 1 : ℝ))) +
          ((n : ℝ) * (n - 1 : ℕ) * (m : ℝ))) =
      criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ) := by
  -- Proof comment: after rewriting the cast of `n - 1`, the recursion side is a pure polynomial
  -- identity in `m` and `n`.
  simp [criticalGeometricBranchingRawMomentPolyTwo, Nat.cast_one, Nat.cast_sub hn]
  ring

/-- The successor step for the cubic raw-moment polynomial matches the
explicit-model derivative recursion. -/
private lemma criticalGeometricBranchingThirdMomentPolySucc
    {n m : ℕ} (hn : 1 ≤ n) :
    (m + 1 : ℝ) *
        ((((n : ℝ) * (n + 1) *
              criticalGeometricBranchingRawMomentPolyTwo (m + 2 : ℝ) (n : ℝ)) -
            (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
              criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ))) +
          ((n : ℝ) * (n - 1 : ℕ) *
            criticalGeometricBranchingRawMomentPolyTwo (m : ℝ) (n : ℝ))) =
      criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ) := by
  -- Proof comment: once the lower-order formulas are substituted, only a cubic polynomial
  -- normalization remains.
  simp [criticalGeometricBranchingRawMomentPolyTwo, criticalGeometricBranchingRawMomentPolyThree,
    Nat.cast_one, Nat.cast_sub hn]
  ring

/-- The successor step for the fourth raw-moment polynomial matches the
explicit-model derivative recursion. -/
private lemma criticalGeometricBranchingFourthMomentPolySucc
    {n m : ℕ} (hn : 1 ≤ n) :
    (m + 1 : ℝ) *
        ((((n : ℝ) * (n + 1) *
              criticalGeometricBranchingRawMomentPolyThree (m + 2 : ℝ) (n : ℝ)) -
            (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
              criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ))) +
          ((n : ℝ) * (n - 1 : ℕ) *
            criticalGeometricBranchingRawMomentPolyThree (m : ℝ) (n : ℝ))) =
      criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ) := by
  -- Proof comment: the quartic successor identity is a pure polynomial normalization once the
  -- cubic raw moments are substituted.
  simp [criticalGeometricBranchingRawMomentPolyThree, criticalGeometricBranchingRawMomentPolyFour,
    Nat.cast_one, Nat.cast_sub hn]
  ring

/-- The successor step for the fifth raw-moment polynomial matches the
explicit-model derivative recursion. -/
private lemma criticalGeometricBranchingFifthMomentPolySucc
    {n m : ℕ} (hn : 1 ≤ n) :
    (m + 1 : ℝ) *
        ((((n : ℝ) * (n + 1) *
              criticalGeometricBranchingRawMomentPolyFour (m + 2 : ℝ) (n : ℝ)) -
            (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
              criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ))) +
          ((n : ℝ) * (n - 1 : ℕ) *
            criticalGeometricBranchingRawMomentPolyFour (m : ℝ) (n : ℝ))) =
      criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ) := by
  -- Proof comment: once the quartic raw-moment formulas are substituted, the fifth-order target
  -- is again just a ring identity.
  simp [criticalGeometricBranchingRawMomentPolyFour, criticalGeometricBranchingRawMomentPolyFive,
    Nat.cast_one, Nat.cast_sub hn]
  ring

/-- The successor step for the sixth raw-moment polynomial matches
the explicit-model derivative recursion. -/
private lemma criticalGeometricBranchingSixthMomentPolySucc
    {n m : ℕ} (hn : 1 ≤ n) :
    (m + 1 : ℝ) *
        ((((n : ℝ) * (n + 1) *
              criticalGeometricBranchingRawMomentPolyFive (m + 2 : ℝ) (n : ℝ)) -
            (((2 : ℝ) * (n : ℝ) ^ 2 - 1) *
              criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ))) +
          ((n : ℝ) * (n - 1 : ℕ) *
            criticalGeometricBranchingRawMomentPolyFive (m : ℝ) (n : ℝ))) =
      criticalGeometricBranchingRawMomentPolySix (m + 1 : ℝ) (n : ℝ) := by
  -- Proof comment: the last raw-moment recursion closes after substituting the quintic formulas
  -- and normalizing one polynomial identity.
  simp [criticalGeometricBranchingRawMomentPolyFive, criticalGeometricBranchingRawMomentPolySix,
    Nat.cast_one, Nat.cast_sub hn]
  ring

/-- The signed second derivative of the explicit positive-generation model
evaluates to `2in + i²` at the origin. -/
private lemma geometricBranchingModel_signedIteratedDerivAtZero_two
    {n i : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ 2 * iteratedDeriv 2 (criticalGeometricBranchingExplicitModel n i) 0 =
      2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
  cases i with
  | zero =>
      -- Proof comment: exponent zero makes the explicit model constant, so every positive
      -- iterated derivative vanishes.
      rw [criticalGeometricBranchingExplicitModel_zero]
      norm_num [iteratedDeriv_const]
  | succ m =>
      -- Proof comment: the `k = 1` recursion reduces the second derivative to the already known
      -- first-derivative values of the neighboring powers.
      have hrec :=
        geometricBranchingModel_signedIteratedDerivAtZero_succ
          (n := n) (m := m) (k := 1) hn
      have hm2 :
          (-1 : ℝ) ^ 1 * iteratedDeriv 1 (criticalGeometricBranchingExplicitModel n (m + 2)) 0 =
            (m + 2 : ℝ) := by
        simpa using
          geometricBranchingModel_signedIteratedDerivAtZero_one
            (n := n) (i := m + 2) hn
      have hm1 :
          (-1 : ℝ) ^ 1 * iteratedDeriv 1 (criticalGeometricBranchingExplicitModel n (m + 1)) 0 =
            (m + 1 : ℝ) := by
        simpa using
          geometricBranchingModel_signedIteratedDerivAtZero_one
            (n := n) (i := m + 1) hn
      have hm0 :
          (-1 : ℝ) ^ 1 * iteratedDeriv 1 (criticalGeometricBranchingExplicitModel n m) 0 =
            (m : ℝ) := by
        simpa using
          geometricBranchingModel_signedIteratedDerivAtZero_one
            (n := n) (i := m) hn
      rw [hm2, hm1, hm0,
        Nat.cast_sub hn] at hrec
      rw [Nat.cast_one] at hrec
      -- Proof comment: the remaining goal is the standalone quadratic polynomial recursion.
      have hpoly :
          (m + 1 : ℝ) *
              ((((n : ℝ) * (n + 1) * (m + 2 : ℝ)) -
                    (((2 : ℝ) * (n : ℝ) ^ 2 - 1) * (m + 1 : ℝ))) +
                ((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ))) =
            criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ) := by
        -- Proof comment: rewrite the polynomial recursion into the same predecessor-coefficient
        -- normal form as `hrec` before composing the equalities.
        calc
          (m + 1 : ℝ) *
              ((((n : ℝ) * (n + 1) * (m + 2 : ℝ)) -
                    (((2 : ℝ) * (n : ℝ) ^ 2 - 1) * (m + 1 : ℝ))) +
                ((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ))) =
              (m + 1 : ℝ) *
                ((((n : ℝ) * (n + 1) * (m + 2 : ℝ)) -
                      (((2 : ℝ) * (n : ℝ) ^ 2 - 1) * (m + 1 : ℝ))) +
                  ((n : ℝ) * (n - 1 : ℕ) * (m : ℝ))) := by
                    congr 1
                    rw [← criticalGeometricBranchingSuccCoefficient_realPred (n := n) hn (m : ℝ)]
          _ = criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ) :=
            criticalGeometricBranchingSecondMomentPolySucc (n := n) (m := m) hn
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using hrec.trans hpoly

/-- The signed third derivative of the explicit positive-generation model
evaluates to `6in² + 6i²n + i³` at the origin. -/
private lemma geometricBranchingModel_signedIteratedDerivAtZero_three
    {n i : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ 3 * iteratedDeriv 3 (criticalGeometricBranchingExplicitModel n i) 0 =
      6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
  cases i with
  | zero =>
      -- Proof comment: exponent zero again gives the constant function `1`, so the third
      -- derivative vanishes.
      rw [criticalGeometricBranchingExplicitModel_zero]
      norm_num [iteratedDeriv_const]
  | succ m =>
      -- Proof comment: substitute the second-derivative polynomial for the neighboring powers
      -- into the `k = 2` recursion and normalize the result.
      have hrec :=
        geometricBranchingModel_signedIteratedDerivAtZero_succ
          (n := n) (m := m) (k := 2) hn
      have hm2 :
          (-1 : ℝ) ^ 2 * iteratedDeriv 2 (criticalGeometricBranchingExplicitModel n (m + 2)) 0 =
            criticalGeometricBranchingRawMomentPolyTwo (m + 2 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyTwo] using
          geometricBranchingModel_signedIteratedDerivAtZero_two
            (n := n) (i := m + 2) hn
      have hm1 :
          (-1 : ℝ) ^ 2 * iteratedDeriv 2 (criticalGeometricBranchingExplicitModel n (m + 1)) 0 =
            criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyTwo] using
          geometricBranchingModel_signedIteratedDerivAtZero_two
            (n := n) (i := m + 1) hn
      have hm0 :
          (-1 : ℝ) ^ 2 * iteratedDeriv 2 (criticalGeometricBranchingExplicitModel n m) 0 =
            criticalGeometricBranchingRawMomentPolyTwo (m : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyTwo] using
          geometricBranchingModel_signedIteratedDerivAtZero_two
            (n := n) (i := m) hn
      rw [hm2, hm1, hm0,
        Nat.cast_sub hn] at hrec
      rw [Nat.cast_one] at hrec
      -- Proof comment: the cubic successor identity is now isolated as a pure algebra lemma.
      have hpoly :
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyTwo (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyTwo (m : ℝ) (n : ℝ)) =
            criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ) := by
        -- Proof comment: normalize the predecessor coefficient on the polynomial side before
        -- chaining it with the derivative recursion.
        calc
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyTwo (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyTwo (m : ℝ) (n : ℝ)) =
              (m + 1 : ℝ) *
                (((n : ℝ) * (n + 1) *
                      criticalGeometricBranchingRawMomentPolyTwo (m + 2 : ℝ) (n : ℝ) -
                    (2 * (n : ℝ) ^ 2 - 1) *
                      criticalGeometricBranchingRawMomentPolyTwo (m + 1 : ℝ) (n : ℝ)) +
                  (n : ℝ) * (n - 1 : ℕ) *
                    criticalGeometricBranchingRawMomentPolyTwo (m : ℝ) (n : ℝ)) := by
                      congr 1
                      rw [← criticalGeometricBranchingSuccCoefficient_realPred (n := n) hn
                        (criticalGeometricBranchingRawMomentPolyTwo (m : ℝ) (n : ℝ))]
          _ = criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ) :=
            criticalGeometricBranchingThirdMomentPolySucc (n := n) (m := m) hn
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using hrec.trans hpoly

/-- The signed fourth derivative of the explicit positive-generation model
evaluates to the fourth raw-moment polynomial at the origin. -/
private lemma geometricBranchingModel_signedIteratedDerivAtZero_four
    {n i : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ 4 * iteratedDeriv 4 (criticalGeometricBranchingExplicitModel n i) 0 =
      24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
        (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
  cases i with
  | zero =>
      -- Proof comment: the exponent-zero branch stays constant, so the fourth signed derivative
      -- is still zero.
      rw [criticalGeometricBranchingExplicitModel_zero]
      norm_num [iteratedDeriv_const]
  | succ m =>
      -- Proof comment: substitute the cubic signed-derivative formulas into the `k = 3`
      -- recursion and collect coefficients.
      have hrec :=
        geometricBranchingModel_signedIteratedDerivAtZero_succ
          (n := n) (m := m) (k := 3) hn
      have hm2 :
          (-1 : ℝ) ^ 3 * iteratedDeriv 3 (criticalGeometricBranchingExplicitModel n (m + 2)) 0 =
            criticalGeometricBranchingRawMomentPolyThree (m + 2 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyThree] using
          geometricBranchingModel_signedIteratedDerivAtZero_three
            (n := n) (i := m + 2) hn
      have hm1 :
          (-1 : ℝ) ^ 3 * iteratedDeriv 3 (criticalGeometricBranchingExplicitModel n (m + 1)) 0 =
            criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyThree] using
          geometricBranchingModel_signedIteratedDerivAtZero_three
            (n := n) (i := m + 1) hn
      have hm0 :
          (-1 : ℝ) ^ 3 * iteratedDeriv 3 (criticalGeometricBranchingExplicitModel n m) 0 =
            criticalGeometricBranchingRawMomentPolyThree (m : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyThree] using
          geometricBranchingModel_signedIteratedDerivAtZero_three
            (n := n) (i := m) hn
      rw [hm2, hm1, hm0,
        Nat.cast_sub hn] at hrec
      rw [Nat.cast_one] at hrec
      -- Proof comment: the quartic successor identity reduces to the dedicated polynomial bridge.
      have hpoly :
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyThree (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyThree (m : ℝ) (n : ℝ)) =
            criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ) := by
        -- Proof comment: as in the cubic case, align the recursion coefficient with the normal
        -- form already produced by `hrec`.
        calc
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyThree (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyThree (m : ℝ) (n : ℝ)) =
              (m + 1 : ℝ) *
                (((n : ℝ) * (n + 1) *
                      criticalGeometricBranchingRawMomentPolyThree (m + 2 : ℝ) (n : ℝ) -
                    (2 * (n : ℝ) ^ 2 - 1) *
                      criticalGeometricBranchingRawMomentPolyThree (m + 1 : ℝ) (n : ℝ)) +
                  (n : ℝ) * (n - 1 : ℕ) *
                    criticalGeometricBranchingRawMomentPolyThree (m : ℝ) (n : ℝ)) := by
                      congr 1
                      rw [← criticalGeometricBranchingSuccCoefficient_realPred (n := n) hn
                        (criticalGeometricBranchingRawMomentPolyThree (m : ℝ) (n : ℝ))]
          _ = criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ) :=
            criticalGeometricBranchingFourthMomentPolySucc (n := n) (m := m) hn
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using hrec.trans hpoly

/-- The signed fifth derivative of the explicit positive-generation model
evaluates to the fifth raw-moment polynomial at the origin. -/
private lemma geometricBranchingModel_signedIteratedDerivAtZero_five
    {n i : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ 5 * iteratedDeriv 5 (criticalGeometricBranchingExplicitModel n i) 0 =
      120 * (i : ℝ) * (n : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
        (120 * (i : ℝ) ^ 3 + 30 * (i : ℝ)) * (n : ℝ) ^ 2 +
        (20 * (i : ℝ) ^ 4 + 10 * (i : ℝ) ^ 2) * (n : ℝ) + (i : ℝ) ^ 5 := by
  cases i with
  | zero =>
      -- Proof comment: the constant explicit model has vanishing fifth derivative.
      rw [criticalGeometricBranchingExplicitModel_zero]
      norm_num [iteratedDeriv_const]
  | succ m =>
      -- Proof comment: the `k = 4` recursion closes after replacing the neighboring fourth
      -- derivatives by their explicit polynomials.
      have hrec :=
        geometricBranchingModel_signedIteratedDerivAtZero_succ
          (n := n) (m := m) (k := 4) hn
      have hm2 :
          (-1 : ℝ) ^ 4 * iteratedDeriv 4 (criticalGeometricBranchingExplicitModel n (m + 2)) 0 =
            criticalGeometricBranchingRawMomentPolyFour (m + 2 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyFour] using
          geometricBranchingModel_signedIteratedDerivAtZero_four
            (n := n) (i := m + 2) hn
      have hm1 :
          (-1 : ℝ) ^ 4 * iteratedDeriv 4 (criticalGeometricBranchingExplicitModel n (m + 1)) 0 =
            criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyFour] using
          geometricBranchingModel_signedIteratedDerivAtZero_four
            (n := n) (i := m + 1) hn
      have hm0 :
          (-1 : ℝ) ^ 4 * iteratedDeriv 4 (criticalGeometricBranchingExplicitModel n m) 0 =
            criticalGeometricBranchingRawMomentPolyFour (m : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyFour] using
          geometricBranchingModel_signedIteratedDerivAtZero_four
            (n := n) (i := m) hn
      rw [hm2, hm1, hm0,
        Nat.cast_sub hn] at hrec
      rw [Nat.cast_one] at hrec
      -- Proof comment: the quintic successor identity is delegated to the pure ring lemma.
      have hpoly :
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyFour (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyFour (m : ℝ) (n : ℝ)) =
            criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ) := by
        -- Proof comment: rewrite the predecessor factor once so the recursive and polynomial
        -- sides are syntactically aligned.
        calc
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyFour (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyFour (m : ℝ) (n : ℝ)) =
              (m + 1 : ℝ) *
                (((n : ℝ) * (n + 1) *
                      criticalGeometricBranchingRawMomentPolyFour (m + 2 : ℝ) (n : ℝ) -
                    (2 * (n : ℝ) ^ 2 - 1) *
                      criticalGeometricBranchingRawMomentPolyFour (m + 1 : ℝ) (n : ℝ)) +
                  (n : ℝ) * (n - 1 : ℕ) *
                    criticalGeometricBranchingRawMomentPolyFour (m : ℝ) (n : ℝ)) := by
                      congr 1
                      rw [← criticalGeometricBranchingSuccCoefficient_realPred (n := n) hn
                        (criticalGeometricBranchingRawMomentPolyFour (m : ℝ) (n : ℝ))]
          _ = criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ) :=
            criticalGeometricBranchingFifthMomentPolySucc (n := n) (m := m) hn
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using hrec.trans hpoly

/-- The signed sixth derivative of the explicit positive-generation model
evaluates to the sixth raw-moment polynomial at the origin. -/
private lemma geometricBranchingModel_signedIteratedDerivAtZero_six
    {n i : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ 6 * iteratedDeriv 6 (criticalGeometricBranchingExplicitModel n i) 0 =
      720 * (i : ℝ) * (n : ℝ) ^ 5 + 1800 * (i : ℝ) ^ 2 * (n : ℝ) ^ 4 +
        (1200 * (i : ℝ) ^ 3 + 360 * (i : ℝ)) * (n : ℝ) ^ 3 +
        (300 * (i : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2) * (n : ℝ) ^ 2 +
        (30 * (i : ℝ) ^ 5 + 30 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) +
        (i : ℝ) ^ 6 := by
  cases i with
  | zero =>
      -- Proof comment: the exponent-zero explicit model is constant, so the sixth derivative
      -- also vanishes.
      rw [criticalGeometricBranchingExplicitModel_zero]
      norm_num [iteratedDeriv_const]
  | succ m =>
      -- Proof comment: the last step substitutes the fifth-derivative formulas into the `k = 5`
      -- recursion and closes by polynomial normalization.
      have hrec :=
        geometricBranchingModel_signedIteratedDerivAtZero_succ
          (n := n) (m := m) (k := 5) hn
      have hm2 :
          (-1 : ℝ) ^ 5 * iteratedDeriv 5 (criticalGeometricBranchingExplicitModel n (m + 2)) 0 =
            criticalGeometricBranchingRawMomentPolyFive (m + 2 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyFive] using
          geometricBranchingModel_signedIteratedDerivAtZero_five
            (n := n) (i := m + 2) hn
      have hm1 :
          (-1 : ℝ) ^ 5 * iteratedDeriv 5 (criticalGeometricBranchingExplicitModel n (m + 1)) 0 =
            criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyFive] using
          geometricBranchingModel_signedIteratedDerivAtZero_five
            (n := n) (i := m + 1) hn
      have hm0 :
          (-1 : ℝ) ^ 5 * iteratedDeriv 5 (criticalGeometricBranchingExplicitModel n m) 0 =
            criticalGeometricBranchingRawMomentPolyFive (m : ℝ) (n : ℝ) := by
        simpa [criticalGeometricBranchingRawMomentPolyFive] using
          geometricBranchingModel_signedIteratedDerivAtZero_five
            (n := n) (i := m) hn
      rw [hm2, hm1, hm0,
        Nat.cast_sub hn] at hrec
      rw [Nat.cast_one] at hrec
      -- Proof comment: the sextic recursion now closes through the dedicated polynomial bridge.
      have hpoly :
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyFive (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyFive (m : ℝ) (n : ℝ)) =
            criticalGeometricBranchingRawMomentPolySix (m + 1 : ℝ) (n : ℝ) := by
        -- Proof comment: the final polynomial bridge needs the same predecessor-cast
        -- normalization and no further analytic input.
        calc
          (m + 1 : ℝ) *
              (((n : ℝ) * (n + 1) *
                    criticalGeometricBranchingRawMomentPolyFive (m + 2 : ℝ) (n : ℝ) -
                  (2 * (n : ℝ) ^ 2 - 1) *
                    criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ)) +
                (n : ℝ) * ((n : ℝ) - 1) *
                  criticalGeometricBranchingRawMomentPolyFive (m : ℝ) (n : ℝ)) =
              (m + 1 : ℝ) *
                (((n : ℝ) * (n + 1) *
                      criticalGeometricBranchingRawMomentPolyFive (m + 2 : ℝ) (n : ℝ) -
                    (2 * (n : ℝ) ^ 2 - 1) *
                      criticalGeometricBranchingRawMomentPolyFive (m + 1 : ℝ) (n : ℝ)) +
                  (n : ℝ) * (n - 1 : ℕ) *
                    criticalGeometricBranchingRawMomentPolyFive (m : ℝ) (n : ℝ)) := by
                      congr 1
                      rw [← criticalGeometricBranchingSuccCoefficient_realPred (n := n) hn
                        (criticalGeometricBranchingRawMomentPolyFive (m : ℝ) (n : ℝ))]
          _ = criticalGeometricBranchingRawMomentPolySix (m + 1 : ℝ) (n : ℝ) :=
            criticalGeometricBranchingSixthMomentPolySucc (n := n) (m := m) hn
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using hrec.trans hpoly

/-- Under the critical geometric Laplace-transform identity, the second moment of `Z_n`
is `2in + i²`. -/
theorem criticalGeometricBranching_second_moment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    moment (fun ω ↦ (Z n ω : ℝ)) 2 (P : Measure Ω) =
      2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
  -- Proof comment: rewrite the second moment as a signed second derivative at `0`, then split
  -- into the zeroth-generation exponential case and the positive-generation explicit model.
  rw [criticalGeometricBranching_moment_eq_signed_iteratedDeriv_at_zero P Z h_laplace 2]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using criticalGeometricBranching_zero_signedIteratedDerivAtZero i 2
  · have hn : 1 ≤ n := Nat.succ_le_of_lt hn_pos
    rw [criticalGeometricBranching_iteratedDerivAtZero_eq_explicitModel
      (n := n) (i := i) (k := 2) hn]
    simpa using
      geometricBranchingModel_signedIteratedDerivAtZero_two
        (n := n) (i := i) hn

/-- Under the critical geometric Laplace-transform identity, the third moment of `Z_n`
is `6in² + 6i²n + i³`. -/
theorem criticalGeometricBranching_third_moment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    moment (fun ω ↦ (Z n ω : ℝ)) 3 (P : Measure Ω) =
      6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
  -- Proof comment: the third moment follows from the same derivative transport, now with the
  -- cubic explicit signed-derivative polynomial.
  rw [criticalGeometricBranching_moment_eq_signed_iteratedDeriv_at_zero P Z h_laplace 3]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using criticalGeometricBranching_zero_signedIteratedDerivAtZero i 3
  · have hn : 1 ≤ n := Nat.succ_le_of_lt hn_pos
    rw [criticalGeometricBranching_iteratedDerivAtZero_eq_explicitModel
      (n := n) (i := i) (k := 3) hn]
    simpa using
      geometricBranchingModel_signedIteratedDerivAtZero_three
        (n := n) (i := i) hn

/-- Under the critical geometric Laplace-transform identity, the fourth moment of `Z_n`
is `24in³ + 36i²n² + (12i³ + 2i)n + i⁴`. -/
theorem criticalGeometricBranching_fourth_moment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    moment (fun ω ↦ (Z n ω : ℝ)) 4 (P : Measure Ω) =
      24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
        (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
  -- Proof comment: transport the fourth signed derivative from the actual Laplace transform to
  -- the explicit model and read off the polynomial closed form.
  rw [criticalGeometricBranching_moment_eq_signed_iteratedDeriv_at_zero P Z h_laplace 4]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using criticalGeometricBranching_zero_signedIteratedDerivAtZero i 4
  · have hn : 1 ≤ n := Nat.succ_le_of_lt hn_pos
    rw [criticalGeometricBranching_iteratedDerivAtZero_eq_explicitModel
      (n := n) (i := i) (k := 4) hn]
    simpa using
      geometricBranchingModel_signedIteratedDerivAtZero_four
        (n := n) (i := i) hn

/-- Under the critical geometric Laplace-transform identity, the fifth moment of `Z_n` is
`120in⁴ + 240i²n³ + (120i³ + 30i)n² + (20i⁴ + 10i²)n + i⁵`. -/
theorem criticalGeometricBranching_fifth_moment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    moment (fun ω ↦ (Z n ω : ℝ)) 5 (P : Measure Ω) =
      120 * (i : ℝ) * (n : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
        (120 * (i : ℝ) ^ 3 + 30 * (i : ℝ)) * (n : ℝ) ^ 2 +
        (20 * (i : ℝ) ^ 4 + 10 * (i : ℝ) ^ 2) * (n : ℝ) + (i : ℝ) ^ 5 := by
  -- Proof comment: the fifth raw moment is the signed fifth derivative at `0`, evaluated either
  -- on the elementary zeroth-generation exponential or on the explicit positive-generation model.
  rw [criticalGeometricBranching_moment_eq_signed_iteratedDeriv_at_zero P Z h_laplace 5]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using criticalGeometricBranching_zero_signedIteratedDerivAtZero i 5
  · have hn : 1 ≤ n := Nat.succ_le_of_lt hn_pos
    rw [criticalGeometricBranching_iteratedDerivAtZero_eq_explicitModel
      (n := n) (i := i) (k := 5) hn]
    simpa using
      geometricBranchingModel_signedIteratedDerivAtZero_five
        (n := n) (i := i) hn

/-- Under the critical geometric Laplace-transform identity, the sixth moment of `Z_n` is
`720in⁵ + 1800i²n⁴ + (1200i³ + 360i)n³ + (300i⁴ + 240i²)n² +
(30i⁵ + 30i³ + 2i)n + i⁶`. -/
theorem criticalGeometricBranching_sixth_moment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    moment (fun ω ↦ (Z n ω : ℝ)) 6 (P : Measure Ω) =
      720 * (i : ℝ) * (n : ℝ) ^ 5 + 1800 * (i : ℝ) ^ 2 * (n : ℝ) ^ 4 +
        (1200 * (i : ℝ) ^ 3 + 360 * (i : ℝ)) * (n : ℝ) ^ 3 +
        (300 * (i : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2) * (n : ℝ) ^ 2 +
        (30 * (i : ℝ) ^ 5 + 30 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) +
        (i : ℝ) ^ 6 := by
  -- Proof comment: this is the final raw-moment transport from the Laplace derivative identity
  -- to the explicit sixth-derivative polynomial of the Möbius model.
  rw [criticalGeometricBranching_moment_eq_signed_iteratedDeriv_at_zero P Z h_laplace 6]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using criticalGeometricBranching_zero_signedIteratedDerivAtZero i 6
  · have hn : 1 ≤ n := Nat.succ_le_of_lt hn_pos
    rw [criticalGeometricBranching_iteratedDerivAtZero_eq_explicitModel
      (n := n) (i := i) (k := 6) hn]
    simpa using
      geometricBranchingModel_signedIteratedDerivAtZero_six
        (n := n) (i := i) hn

/-- If the branching process starts from `0`, then every later
generation is almost surely `0`. -/
private lemma criticalGeometricBranching_ae_eq_zero_of_zero_start
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) (h_zero : i = 0) :
    (fun ω ↦ (Z n ω : ℝ)) =ᵐ[(P : Measure Ω)] fun _ ↦ 0 := by
  let μ : Measure Ω := (P : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  have hExp_eq_one : ∫ ω, Real.exp (-(X ω)) ∂μ = 1 := by
    have hLaplace := h_laplace 1 zero_le_one
    rw [h_zero] at hLaplace
    simpa [X, μ, criticalGeometricBranchingLaplaceTransform] using hLaplace
  have hExp_int : Integrable (fun ω ↦ Real.exp (-(X ω))) μ := by
    apply Integrable.of_integral_ne_zero
    rw [hExp_eq_one]
    norm_num
  have h_nonneg :
      0 ≤ᵐ[μ] fun ω ↦ 1 - Real.exp (-(X ω)) := by
    filter_upwards with ω
    have hX_nonneg : 0 ≤ X ω := by positivity
    have hExp_le_one : Real.exp (-(X ω)) ≤ 1 := by
      simpa using Real.exp_le_one_iff.mpr (by linarith : -(X ω) ≤ 0)
    exact sub_nonneg.mpr hExp_le_one
  have h_zero_int : ∫ ω, (1 - Real.exp (-(X ω))) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hExp_int, integral_const, hExp_eq_one]
    simp [μ]
  have h_zero_ae :
      (fun ω ↦ 1 - Real.exp (-(X ω))) =ᵐ[μ] fun _ ↦ 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_nonneg
      ((integrable_const _).sub hExp_int)).1 h_zero_int
  -- Proof comment: `1 - exp (-X) = 0` forces `exp (-X) = 1`, hence `X = 0` almost everywhere.
  refine h_zero_ae.mono ?_
  intro ω hω
  have hExp_eq : Real.exp (-(X ω)) = 1 := by
    linarith
  have hArg_zero : -(X ω) = 0 := (Real.exp_eq_one_iff (x := -(X ω))).1 hExp_eq
  have hX_zero : X ω = 0 := by linarith
  simpa [X] using hX_zero

/-- The sixth power of the generation-size variable is integrable. -/
private lemma criticalGeometricBranching_integrable_pow_six
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    Integrable (fun ω ↦ (Z n ω : ℝ) ^ 6) (P : Measure Ω) := by
  exact (integrable_pow_and_moment_eq_of_analytic_laplace_model
    (fun ω ↦ (Z n ω : ℝ)) (criticalGeometricBranchingLaplaceTransform n i)
    (criticalGeometricBranching_aemeasurable P Z h_laplace)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (criticalGeometricBranchingLaplaceTransform_analyticAt_zero n i)
    (fun {_} ht ↦ criticalGeometricBranchingLaplaceTransform_eq_mgf_neg P Z h_laplace ht)
    6).1

/-- Every power of the generation-size variable up to degree `6` is
integrable. -/
private lemma criticalGeometricBranching_integrable_pow_le_six
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) {p : ℕ} (hp : p ≤ 6) :
    Integrable (fun ω ↦ (Z n ω : ℝ) ^ p) (P : Measure Ω) := by
  let μ : Measure Ω := (P : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  have hX_ae : AEMeasurable X μ := criticalGeometricBranching_aemeasurable P Z h_laplace
  have h6 : Integrable (fun ω ↦ X ω ^ 6) μ := by
    simpa [X, μ] using criticalGeometricBranching_integrable_pow_six P Z h_laplace
  have h6norm : Integrable (fun ω ↦ ‖X ω‖ ^ 6) μ := by
    have hX_nonneg : ∀ ω, 0 ≤ X ω := fun ω ↦ by positivity
    refine h6.congr ?_
    filter_upwards [Eventually.of_forall hX_nonneg] with ω hω
    simp [Real.norm_eq_abs, abs_of_nonneg hω]
  have hpnorm :
      Integrable (fun ω ↦ ‖X ω‖ ^ p) μ :=
    integrable_norm_pow_of_le hX_ae.aestronglyMeasurable hp h6norm
  -- Proof comment: the population size is nonnegative, so absolute values disappear after the
  -- finite-measure power estimate is descended from degree `6`.
  have hX_nonneg : ∀ ω, 0 ≤ X ω := fun ω ↦ by positivity
  refine hpnorm.congr ?_
  filter_upwards [Eventually.of_forall hX_nonneg] with ω hω
  simp [X]

/-- Under the critical geometric Laplace-transform identity, the second central moment of
`Z_n` is `2in`. -/
theorem criticalGeometricBranching_second_centralMoment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    centralMoment (fun ω ↦ (Z n ω : ℝ)) 2 (P : Measure Ω) =
      2 * (i : ℝ) * (n : ℝ) := by
  let μ : Measure Ω := (P : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = (i : ℝ) := by
    -- Proof comment: the center in the second central moment is the first raw moment `i`.
    simpa [X, μ, moment_one] using
      (criticalGeometricBranching_first_moment P Z (i := i) (n := n) h_laplace)
  have hX : Integrable X μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 1) (by norm_num)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 2) (by norm_num)
  have h2 : moment X 2 μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [X, μ] using
      (criticalGeometricBranching_second_moment P Z (i := i) (n := n) h_laplace)
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  rw [ProbabilityTheory.centralMoment, hmean]
  change ∫ ω, (X ω - (i : ℝ)) ^ 2 ∂μ = 2 * (i : ℝ) * (n : ℝ)
  rw [show (fun ω ↦ (X ω - (i : ℝ)) ^ 2) =
      fun ω ↦ X ω ^ 2 - (2 * (i : ℝ)) * X ω + (i : ℝ) ^ 2 by
    funext ω
    ring]
  -- Proof comment: expand the square, integrate termwise, and insert the first two raw moments.
  have hA : Integrable (fun ω ↦ X ω ^ 2 - (2 * (i : ℝ)) * X ω) μ := by
    exact hX2.sub (hX.const_mul _)
  rw [integral_add hA (integrable_const _)]
  rw [integral_sub hX2 (hX.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt2, hmean]
  simp [μ]
  ring

/-- Under the critical geometric Laplace-transform identity, the third central moment of
`Z_n` is `6in²`. -/
theorem criticalGeometricBranching_third_centralMoment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    centralMoment (fun ω ↦ (Z n ω : ℝ)) 3 (P : Measure Ω) =
      6 * (i : ℝ) * (n : ℝ) ^ 2 := by
  let μ : Measure Ω := (P : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = (i : ℝ) := by
    -- Proof comment: rewrite the center by the already-proved first raw moment.
    simpa [X, μ, moment_one] using
      (criticalGeometricBranching_first_moment P Z (i := i) (n := n) h_laplace)
  have hX : Integrable X μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 1) (by norm_num)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 3) (by norm_num)
  have h2 : moment X 2 μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [X, μ] using
      (criticalGeometricBranching_second_moment P Z (i := i) (n := n) h_laplace)
  have h3 :
      moment X 3 μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [X, μ] using
      (criticalGeometricBranching_third_moment P Z (i := i) (n := n) h_laplace)
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  rw [ProbabilityTheory.centralMoment, hmean]
  change ∫ ω, (X ω - (i : ℝ)) ^ 3 ∂μ = 6 * (i : ℝ) * (n : ℝ) ^ 2
  rw [show (fun ω ↦ (X ω - (i : ℝ)) ^ 3) =
      fun ω ↦
        (X ω ^ 3 - (3 * (i : ℝ)) * X ω ^ 2) +
          ((3 * (i : ℝ) ^ 2) * X ω - (i : ℝ) ^ 3) by
    funext ω
    ring]
  -- Proof comment: the cubic expansion leaves only the first three raw moments.
  have hA : Integrable (fun ω ↦ X ω ^ 3 - (3 * (i : ℝ)) * X ω ^ 2) μ := by
    exact hX3.sub (hX2.const_mul _)
  have hB : Integrable (fun ω ↦ (3 * (i : ℝ) ^ 2) * X ω - (i : ℝ) ^ 3) μ := by
    exact (hX.const_mul _).sub (integrable_const _)
  rw [integral_add hA hB]
  rw [integral_sub hX3 (hX2.const_mul _)]
  rw [integral_sub (hX.const_mul _) (integrable_const _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt3, hInt2, hmean]
  simp [μ]
  ring

/-- Under the critical geometric Laplace-transform identity, the fourth central moment of
`Z_n` is `24in³ + 12i²n² + 2in`. -/
theorem criticalGeometricBranching_fourth_centralMoment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    centralMoment (fun ω ↦ (Z n ω : ℝ)) 4 (P : Measure Ω) =
      24 * (i : ℝ) * (n : ℝ) ^ 3 + 12 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
        2 * (i : ℝ) * (n : ℝ) := by
  let μ : Measure Ω := (P : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = (i : ℝ) := by
    -- Proof comment: identify the center in the quartic central moment with the first raw moment.
    simpa [X, μ, moment_one] using
      (criticalGeometricBranching_first_moment P Z (i := i) (n := n) h_laplace)
  have hX : Integrable X μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 1) (by norm_num)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 3) (by norm_num)
  have hX4 : Integrable (fun ω ↦ X ω ^ 4) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 4) (by norm_num)
  have h2 : moment X 2 μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [X, μ] using
      (criticalGeometricBranching_second_moment P Z (i := i) (n := n) h_laplace)
  have h3 :
      moment X 3 μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [X, μ] using
      (criticalGeometricBranching_third_moment P Z (i := i) (n := n) h_laplace)
  have h4 :
      moment X 4 μ =
        24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
          (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
    simpa [X, μ] using
      (criticalGeometricBranching_fourth_moment P Z (i := i) (n := n) h_laplace)
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  have hInt4 :
      ∫ ω, X ω ^ 4 ∂μ =
        24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
          (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
    simpa [moment_def] using h4
  rw [ProbabilityTheory.centralMoment, hmean]
  change
    ∫ ω, (X ω - (i : ℝ)) ^ 4 ∂μ =
      24 * (i : ℝ) * (n : ℝ) ^ 3 + 12 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
        2 * (i : ℝ) * (n : ℝ)
  rw [show (fun ω ↦ (X ω - (i : ℝ)) ^ 4) =
      fun ω ↦
        ((X ω ^ 4 - (4 * (i : ℝ)) * X ω ^ 3) +
            ((6 * (i : ℝ) ^ 2) * X ω ^ 2 - (4 * (i : ℝ) ^ 3) * X ω)) +
          (i : ℝ) ^ 4 by
    funext ω
    ring]
  -- Proof comment: integrate the quartic binomial expansion and substitute the raw moments.
  have hA : Integrable (fun ω ↦ X ω ^ 4 - (4 * (i : ℝ)) * X ω ^ 3) μ := by
    exact hX4.sub (hX3.const_mul _)
  have hB : Integrable (fun ω ↦ (6 * (i : ℝ) ^ 2) * X ω ^ 2 - (4 * (i : ℝ) ^ 3) * X ω) μ := by
    exact (hX2.const_mul _).sub (hX.const_mul _)
  have hAB :
      Integrable
        (fun ω ↦
          (X ω ^ 4 - (4 * (i : ℝ)) * X ω ^ 3) +
            ((6 * (i : ℝ) ^ 2) * X ω ^ 2 - (4 * (i : ℝ) ^ 3) * X ω)) μ := by
    exact hA.add hB
  rw [integral_add hAB (integrable_const _)]
  rw [integral_add hA hB]
  rw [integral_sub hX4 (hX3.const_mul _)]
  rw [integral_sub (hX2.const_mul _) (hX.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt4, hInt3, hInt2, hmean]
  simp [μ]
  ring

/-- Under the critical geometric Laplace-transform identity, the fifth central moment of
`Z_n` is `120in⁴ + 120i²n³ + 30in²`. -/
theorem criticalGeometricBranching_fifth_centralMoment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    centralMoment (fun ω ↦ (Z n ω : ℝ)) 5 (P : Measure Ω) =
      120 * (i : ℝ) * (n : ℝ) ^ 4 + 120 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
        30 * (i : ℝ) * (n : ℝ) ^ 2 := by
  let μ : Measure Ω := (P : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = (i : ℝ) := by
    -- Proof comment: replace the centering constant by the first raw moment `i`.
    simpa [X, μ, moment_one] using
      (criticalGeometricBranching_first_moment P Z (i := i) (n := n) h_laplace)
  have hX : Integrable X μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 1) (by norm_num)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 3) (by norm_num)
  have hX4 : Integrable (fun ω ↦ X ω ^ 4) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 4) (by norm_num)
  have hX5 : Integrable (fun ω ↦ X ω ^ 5) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 5) (by norm_num)
  have h2 : moment X 2 μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [X, μ] using
      (criticalGeometricBranching_second_moment P Z (i := i) (n := n) h_laplace)
  have h3 :
      moment X 3 μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [X, μ] using
      (criticalGeometricBranching_third_moment P Z (i := i) (n := n) h_laplace)
  have h4 :
      moment X 4 μ =
        24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
          (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
    simpa [X, μ] using
      (criticalGeometricBranching_fourth_moment P Z (i := i) (n := n) h_laplace)
  have h5 :
      moment X 5 μ =
        120 * (i : ℝ) * (n : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
          (120 * (i : ℝ) ^ 3 + 30 * (i : ℝ)) * (n : ℝ) ^ 2 +
          (20 * (i : ℝ) ^ 4 + 10 * (i : ℝ) ^ 2) * (n : ℝ) + (i : ℝ) ^ 5 := by
    simpa [X, μ] using
      (criticalGeometricBranching_fifth_moment P Z (i := i) (n := n) h_laplace)
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  have hInt4 :
      ∫ ω, X ω ^ 4 ∂μ =
        24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
          (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
    simpa [moment_def] using h4
  have hInt5 :
      ∫ ω, X ω ^ 5 ∂μ =
        120 * (i : ℝ) * (n : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
          (120 * (i : ℝ) ^ 3 + 30 * (i : ℝ)) * (n : ℝ) ^ 2 +
          (20 * (i : ℝ) ^ 4 + 10 * (i : ℝ) ^ 2) * (n : ℝ) + (i : ℝ) ^ 5 := by
    simpa [moment_def] using h5
  rw [ProbabilityTheory.centralMoment, hmean]
  change
    ∫ ω, (X ω - (i : ℝ)) ^ 5 ∂μ =
      120 * (i : ℝ) * (n : ℝ) ^ 4 + 120 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
        30 * (i : ℝ) * (n : ℝ) ^ 2
  rw [show (fun ω ↦ (X ω - (i : ℝ)) ^ 5) =
      fun ω ↦
        ((X ω ^ 5 - (5 * (i : ℝ)) * X ω ^ 4) +
            ((10 * (i : ℝ) ^ 2) * X ω ^ 3 - (10 * (i : ℝ) ^ 3) * X ω ^ 2)) +
          ((5 * (i : ℝ) ^ 4) * X ω - (i : ℝ) ^ 5) by
    funext ω
    ring]
  -- Proof comment: the quintic expansion integrates termwise against the first five raw moments.
  have hA : Integrable (fun ω ↦ X ω ^ 5 - (5 * (i : ℝ)) * X ω ^ 4) μ := by
    exact hX5.sub (hX4.const_mul _)
  have hB :
      Integrable (fun ω ↦ (10 * (i : ℝ) ^ 2) * X ω ^ 3 - (10 * (i : ℝ) ^ 3) * X ω ^ 2) μ := by
    exact (hX3.const_mul _).sub (hX2.const_mul _)
  have hC : Integrable (fun ω ↦ (5 * (i : ℝ) ^ 4) * X ω - (i : ℝ) ^ 5) μ := by
    exact (hX.const_mul _).sub (integrable_const _)
  have hAB :
      Integrable
        (fun ω ↦
          (X ω ^ 5 - (5 * (i : ℝ)) * X ω ^ 4) +
            ((10 * (i : ℝ) ^ 2) * X ω ^ 3 - (10 * (i : ℝ) ^ 3) * X ω ^ 2)) μ := by
    exact hA.add hB
  rw [integral_add hAB hC]
  rw [integral_add hA hB]
  rw [integral_sub hX5 (hX4.const_mul _)]
  rw [integral_sub (hX3.const_mul _) (hX2.const_mul _)]
  rw [integral_sub (hX.const_mul _) (integrable_const _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt5, hInt4, hInt3, hInt2, hmean]
  simp [μ]
  ring

/-- Under the critical geometric Laplace-transform identity, the sixth central moment of `Z_n` is
`720in⁵ + 1080i²n⁴ + (120i³ + 360i)n³ + 60i²n² + 2in`. -/
theorem criticalGeometricBranching_sixth_centralMoment
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → ℕ) {i n : ℕ}
    (h_laplace : HasCriticalGeometricBranchingLaplaceTransform P Z i n) :
    centralMoment (fun ω ↦ (Z n ω : ℝ)) 6 (P : Measure Ω) =
      720 * (i : ℝ) * (n : ℝ) ^ 5 + 1080 * (i : ℝ) ^ 2 * (n : ℝ) ^ 4 +
        (120 * (i : ℝ) ^ 3 + 360 * (i : ℝ)) * (n : ℝ) ^ 3 +
        60 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 + 2 * (i : ℝ) * (n : ℝ) := by
  let μ : Measure Ω := (P : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Z n ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = (i : ℝ) := by
    -- Proof comment: rewrite the centering constant in `centralMoment` as the first raw moment.
    simpa [X, μ, moment_one] using
      (criticalGeometricBranching_first_moment P Z (i := i) (n := n) h_laplace)
  have hX : Integrable X μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 1) (by norm_num)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 3) (by norm_num)
  have hX4 : Integrable (fun ω ↦ X ω ^ 4) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 4) (by norm_num)
  have hX5 : Integrable (fun ω ↦ X ω ^ 5) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 5) (by norm_num)
  have hX6 : Integrable (fun ω ↦ X ω ^ 6) μ := by
    simpa [X, μ] using
      criticalGeometricBranching_integrable_pow_le_six P Z h_laplace (p := 6) (by norm_num)
  have h2 : moment X 2 μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [X, μ] using
      (criticalGeometricBranching_second_moment P Z (i := i) (n := n) h_laplace)
  have h3 :
      moment X 3 μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [X, μ] using
      (criticalGeometricBranching_third_moment P Z (i := i) (n := n) h_laplace)
  have h4 :
      moment X 4 μ =
        24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
          (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
    simpa [X, μ] using
      (criticalGeometricBranching_fourth_moment P Z (i := i) (n := n) h_laplace)
  have h5 :
      moment X 5 μ =
        120 * (i : ℝ) * (n : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
          (120 * (i : ℝ) ^ 3 + 30 * (i : ℝ)) * (n : ℝ) ^ 2 +
          (20 * (i : ℝ) ^ 4 + 10 * (i : ℝ) ^ 2) * (n : ℝ) + (i : ℝ) ^ 5 := by
    simpa [X, μ] using
      (criticalGeometricBranching_fifth_moment P Z (i := i) (n := n) h_laplace)
  have h6 :
      moment X 6 μ =
        720 * (i : ℝ) * (n : ℝ) ^ 5 + 1800 * (i : ℝ) ^ 2 * (n : ℝ) ^ 4 +
          (1200 * (i : ℝ) ^ 3 + 360 * (i : ℝ)) * (n : ℝ) ^ 3 +
          (300 * (i : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2) * (n : ℝ) ^ 2 +
          (30 * (i : ℝ) ^ 5 + 30 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) +
          (i : ℝ) ^ 6 := by
    simpa [X, μ] using
      (criticalGeometricBranching_sixth_moment P Z (i := i) (n := n) h_laplace)
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (i : ℝ) * (n : ℝ) + (i : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (i : ℝ) * (n : ℝ) ^ 2 + 6 * (i : ℝ) ^ 2 * (n : ℝ) + (i : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  have hInt4 :
      ∫ ω, X ω ^ 4 ∂μ =
        24 * (i : ℝ) * (n : ℝ) ^ 3 + 36 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 +
          (12 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) + (i : ℝ) ^ 4 := by
    simpa [moment_def] using h4
  have hInt5 :
      ∫ ω, X ω ^ 5 ∂μ =
        120 * (i : ℝ) * (n : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2 * (n : ℝ) ^ 3 +
          (120 * (i : ℝ) ^ 3 + 30 * (i : ℝ)) * (n : ℝ) ^ 2 +
          (20 * (i : ℝ) ^ 4 + 10 * (i : ℝ) ^ 2) * (n : ℝ) + (i : ℝ) ^ 5 := by
    simpa [moment_def] using h5
  have hInt6 :
      ∫ ω, X ω ^ 6 ∂μ =
        720 * (i : ℝ) * (n : ℝ) ^ 5 + 1800 * (i : ℝ) ^ 2 * (n : ℝ) ^ 4 +
          (1200 * (i : ℝ) ^ 3 + 360 * (i : ℝ)) * (n : ℝ) ^ 3 +
          (300 * (i : ℝ) ^ 4 + 240 * (i : ℝ) ^ 2) * (n : ℝ) ^ 2 +
          (30 * (i : ℝ) ^ 5 + 30 * (i : ℝ) ^ 3 + 2 * (i : ℝ)) * (n : ℝ) +
          (i : ℝ) ^ 6 := by
    simpa [moment_def] using h6
  rw [ProbabilityTheory.centralMoment, hmean]
  change
    ∫ ω, (X ω - (i : ℝ)) ^ 6 ∂μ =
      720 * (i : ℝ) * (n : ℝ) ^ 5 + 1080 * (i : ℝ) ^ 2 * (n : ℝ) ^ 4 +
        (120 * (i : ℝ) ^ 3 + 360 * (i : ℝ)) * (n : ℝ) ^ 3 +
        60 * (i : ℝ) ^ 2 * (n : ℝ) ^ 2 + 2 * (i : ℝ) * (n : ℝ)
  rw [show (fun ω ↦ (X ω - (i : ℝ)) ^ 6) =
      fun ω ↦
        ((X ω ^ 6 - (6 * (i : ℝ)) * X ω ^ 5) +
            ((15 * (i : ℝ) ^ 2) * X ω ^ 4 - (20 * (i : ℝ) ^ 3) * X ω ^ 3)) +
          (((15 * (i : ℝ) ^ 4) * X ω ^ 2 - (6 * (i : ℝ) ^ 5) * X ω) + (i : ℝ) ^ 6) by
    funext ω
    ring]
  -- Proof comment: the sextic expansion reduces the centered moment to a fixed linear
  -- combination of the first six raw moments.
  have hA : Integrable (fun ω ↦ X ω ^ 6 - (6 * (i : ℝ)) * X ω ^ 5) μ := by
    exact hX6.sub (hX5.const_mul _)
  have hB :
      Integrable (fun ω ↦ (15 * (i : ℝ) ^ 2) * X ω ^ 4 - (20 * (i : ℝ) ^ 3) * X ω ^ 3) μ := by
    exact (hX4.const_mul _).sub (hX3.const_mul _)
  have hC : Integrable (fun ω ↦ (15 * (i : ℝ) ^ 4) * X ω ^ 2 - (6 * (i : ℝ) ^ 5) * X ω) μ := by
    exact (hX2.const_mul _).sub (hX.const_mul _)
  have hAB :
      Integrable
        (fun ω ↦
          (X ω ^ 6 - (6 * (i : ℝ)) * X ω ^ 5) +
            ((15 * (i : ℝ) ^ 2) * X ω ^ 4 - (20 * (i : ℝ) ^ 3) * X ω ^ 3)) μ := by
    exact hA.add hB
  have hCD :
      Integrable
        (fun ω ↦
          ((15 * (i : ℝ) ^ 4) * X ω ^ 2 - (6 * (i : ℝ) ^ 5) * X ω) + (i : ℝ) ^ 6) μ := by
    exact hC.add (integrable_const _)
  rw [integral_add hAB hCD]
  rw [integral_add hA hB]
  rw [integral_add hC (integrable_const _)]
  rw [integral_sub hX6 (hX5.const_mul _)]
  rw [integral_sub (hX4.const_mul _) (hX3.const_mul _)]
  rw [integral_sub (hX2.const_mul _) (hX.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt6, hInt5, hInt4, hInt3, hInt2, hmean]
  simp [μ]
  ring

end ProbabilityTheory
