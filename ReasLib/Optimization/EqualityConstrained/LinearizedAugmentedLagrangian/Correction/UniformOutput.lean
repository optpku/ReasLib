/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Probability.PMF.Uniform
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StochasticMoments
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StochasticResidual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput
public import ReasLib.MeasureTheory.Measure.Prod
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticSchedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticPrefixBounds
public import ReasLib.Data.Finset.AdjacentSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform output for stochastic correction runs

An independent uniform successor index selects a corrected primal point and its
multiplier. The squared KKT residual under the product law averages the fixed-index
residual mean squares, each controlled by neighboring base-step and estimator-error
moments. Almost-sure prefix admissibility supplies regularity at the selectable
points and yields the inverse-iteration residual rate for a scheduled SPIDER run.
Measurability and this rate give a stochastic ε-KKT pair at the stated iteration threshold.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.Correction

open LALM.StochasticRun.UniformOutput

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace StochasticRun

open SPIDER.Correction

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

/-- Every corrected base-step mean square is
nonnegative. -/
private lemma baseStepMeanSquare_nonneg
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    0 ≤ run.baseStepMeanSquare k := by
  -- Integrate the pointwise nonnegative squared norm.
  rw [run.baseStepMeanSquare_def]
  exact integral_nonneg fun ω ↦ sq_nonneg ‖run.baseStep k ω‖

/-- Every corrected gradient-error mean square is
nonnegative. -/
private lemma gradientErrorMeanSquare_nonneg
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) :
    0 ≤ run.gradientErrorMeanSquare k := by
  -- Integrate the pointwise nonnegative squared norm.
  rw [run.gradientErrorMeanSquare_def]
  exact integral_nonneg fun ω ↦ sq_nonneg ‖run.gradientError k ω‖

/-- A fixed corrected stochastic residual mean square
is controlled by its two neighboring base-step and estimator-error moments. -/
private lemma fixedResidualMeanSquare_le
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    {K k : ℕ} (h_admissible : run.IsAdmissiblePrefix K)
    (hk_pos : 1 ≤ k) (hk : k < K) :
    KKT.Stochastic.residualMeanSquare ℙ f c
        (run.point (k + 1)) (run.multiplier (k + 1)) ≤
      ENNReal.ofReal
        (stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run.baseStepMeanSquare k + run.baseStepMeanSquare (k - 1) +
            run.gradientErrorMeanSquare k +
              run.gradientErrorMeanSquare (k - 1))) := by
  let C := stochasticResidualConstant h params.delta params.beta params.rho
    params.multiplierBound
  let moments : Ω → ℝ := fun ω ↦
    ‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2 +
      ‖run.gradientError k ω‖ ^ 2 + ‖run.gradientError (k - 1) ω‖ ^ 2
  -- Package the four integrable moment components before applying monotonicity.
  have hstepK := run.integrable_baseStepSquare h_admissible hk
  have hkPrev : k - 1 < K := by omega
  have hstepPrev := run.integrable_baseStepSquare h_admissible hkPrev
  have herrorK := run.integrable_gradientErrorSquare h_admissible hk
  have herrorPrev := run.integrable_gradientErrorSquare h_admissible hkPrev
  have hmoments : Integrable moments ℙ :=
    ((hstepK.add hstepPrev).add herrorK).add herrorPrev
  have hright : Integrable (fun ω ↦ C * moments ω) ℙ :=
    hmoments.const_mul C
  have hC : 0 ≤ C := stochasticResidualConstant_nonneg h params
  have hmomentsNonneg (ω : Ω) : 0 ≤ moments ω := by
    dsimp only [moments]
    positivity
  have hrightNonneg : 0 ≤ᵐ[ℙ] fun ω ↦ C * moments ω :=
    ae_of_all ℙ fun ω ↦ mul_nonneg hC (hmomentsNonneg ω)
  have hpath (ω : Ω) : run.BoundedAdmissiblePath K ω := by
    -- Repackage the global admissible-prefix certificate at this sample path.
    constructor
    · intro j hj
      exact (run.isAdmissiblePrefix_iff K).1 h_admissible j hj ω
    · intro j hj
      exact (run.admissiblePrefix_normBounds K h_admissible).1 j hj ω
    · intro j hj
      exact (run.admissiblePrefix_normBounds K h_admissible).2 j hj ω
  -- Normalize the integral of the four-term moment sum through public definitions.
  have hmomentsIntegral :
      (∫ ω, moments ω ∂ℙ) =
        run.baseStepMeanSquare k + run.baseStepMeanSquare (k - 1) +
          run.gradientErrorMeanSquare k +
            run.gradientErrorMeanSquare (k - 1) := by
    have hfirst := integral_add hstepK hstepPrev
    have hsecond := integral_add (hstepK.add hstepPrev) herrorK
    have hthird := integral_add ((hstepK.add hstepPrev).add herrorK) herrorPrev
    have hsecond' :
        (∫ ω, ‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2 +
            ‖run.gradientError k ω‖ ^ 2 ∂ℙ) =
          (∫ ω, ‖run.baseStep k ω‖ ^ 2 +
              ‖run.baseStep (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂ℙ := by
      simpa only [Pi.add_apply] using hsecond
    calc
      (∫ ω, moments ω ∂ℙ) =
          (∫ ω, ‖run.baseStep k ω‖ ^ 2 +
              ‖run.baseStep (k - 1) ω‖ ^ 2 +
              ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        simpa only [moments, Pi.add_apply] using hthird
      _ = ((∫ ω, ‖run.baseStep k ω‖ ^ 2 +
              ‖run.baseStep (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
          ∫ ω, ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        rw [hsecond']
      _ = (((∫ ω, ‖run.baseStep k ω‖ ^ 2 ∂ℙ) +
              ∫ ω, ‖run.baseStep (k - 1) ω‖ ^ 2 ∂ℙ) +
            ∫ ω, ‖run.gradientError k ω‖ ^ 2 ∂ℙ) +
          ∫ ω, ‖run.gradientError (k - 1) ω‖ ^ 2 ∂ℙ := by
        rw [hfirst]
      _ = run.baseStepMeanSquare k + run.baseStepMeanSquare (k - 1) +
          run.gradientErrorMeanSquare k +
            run.gradientErrorMeanSquare (k - 1) := by
        rw [run.baseStepMeanSquare_def, run.baseStepMeanSquare_def,
          run.gradientErrorMeanSquare_def, run.gradientErrorMeanSquare_def]
  rw [KKT.Stochastic.residualMeanSquare_def]
  calc
    (∫⁻ ω, ENNReal.ofReal
        (KKT.residual f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω) ^ 2) ∂ℙ) ≤
        ∫⁻ ω, ENNReal.ofReal (C * moments ω) ∂ℙ := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      exact stochasticResidual_sq_le run (hpath ω) hk_pos hk
    _ = ENNReal.ofReal (∫ ω, C * moments ω ∂ℙ) :=
      (ofReal_integral_eq_lintegral_ofReal hright hrightNonneg).symm
    _ = ENNReal.ofReal (C * ∫ ω, moments ω ∂ℙ) := by
      rw [integral_const_mul]
    _ = ENNReal.ofReal
        (stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run.baseStepMeanSquare k + run.baseStepMeanSquare (k - 1) +
            run.gradientErrorMeanSquare k +
              run.gradientErrorMeanSquare (k - 1))) := by
      rw [hmomentsIntegral]

omit [IsProbabilityMeasure ℙ] in
/-- Stochastic residual mean square depends only on
the almost-everywhere classes of the point and multiplier maps. -/
private lemma residualMeanSquare_congr
    {x x' : Ω → EuclideanSpace ℝ (Fin n)}
    {multiplier multiplier' : Ω → EuclideanSpace ℝ (Fin m)}
    (hx : x =ᵐ[ℙ] x') (hmultiplier : multiplier =ᵐ[ℙ] multiplier') :
    KKT.Stochastic.residualMeanSquare ℙ f c x multiplier =
      KKT.Stochastic.residualMeanSquare ℙ f c x' multiplier' := by
  -- Rewrite the defining lintegrals and use pointwise AE equality of both inputs.
  rw [KKT.Stochastic.residualMeanSquare_def,
    KKT.Stochastic.residualMeanSquare_def]
  exact lintegral_congr_ae
    (hx.comp₂
      (fun point dual ↦ ENNReal.ofReal (KKT.residual f c point dual ^ 2))
      hmultiplier)

/-- Every corrected successor point that can be
selected by the uniform output law lies in the regularity region almost surely. -/
@[expose] def UniformOutput.HasRegularOutputPoints
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ᵐ ω ∂ℙ, ∀ k ∈ Finset.Icc 1 (K - 1), run.point (k + 1) ω ∈ h.region

/-- Regularity of uniform output points means almost-sure regularity of
each corrected successor at a selectable index. -/
theorem UniformOutput.hasRegularOutputPoints_iff
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b) (K : ℕ) :
    UniformOutput.HasRegularOutputPoints run K ↔
      ∀ᵐ ω ∂ℙ, ∀ k ∈ Finset.Icc 1 (K - 1), run.point (k + 1) ω ∈ h.region :=
  Iff.rfl

/-- Almost-sure corrected prefix admissibility
supplies regularity-region support for the uniform output law. -/
theorem UniformOutput.hasRegularOutputPoints_of_isAEAdmissiblePrefix
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (h_admissible : run.IsAEAdmissiblePrefix K) :
    UniformOutput.HasRegularOutputPoints run K := by
  have hAdmissibleAE := (isAEAdmissiblePrefix_iff run K).mp h_admissible
  filter_upwards [hAdmissibleAE] with ω hω
  intro k hk
  have hkBounds := Finset.mem_Icc.mp hk
  have hkOne : 1 ≤ k := hkBounds.1
  have hkLe : k ≤ K - 1 := hkBounds.2
  have hKNe : K ≠ 0 := by
    intro hKZero
    subst K
    omega
  have hKPos : 0 < K := Nat.pos_of_ne_zero hKNe
  have hkLt : k < K :=
    (Nat.le_sub_one_iff_lt hKPos).mp hkLe
  have hadmissible :
      IsAdmissible h (run.point k ω) (run.baseStep k ω) :=
    (isAdmissible_iff h _ _).mpr (hω k hkLt)
  rw [run.point_succ]
  exact nextPoint_mem_region h (run.point k ω) (run.baseStep k ω) hadmissible

/-- The corrected product-law residual mean square is
the uniform finite average of the fixed-index corrected residual mean squares. -/
theorem UniformOutput.residualMeanSquare_eq_expect
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K)
    (h_support : UniformOutput.HasRegularOutputPoints run K) :
    KKT.Stochastic.residualMeanSquare
        (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
        (UniformOutput.point run) (UniformOutput.multiplier run) =
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.Stochastic.residualMeanSquare ℙ f c
          (run.point (k + 1)) (run.multiplier (k + 1))) /
        (Finset.Icc 1 (K - 1)).card := by
  -- Name the finite index law and the residual sections used by Tonelli.
  let s := Finset.Icc 1 (K - 1)
  let p := LALM.StochasticRun.UniformOutput.indexLaw K hK
  let residualSquare : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal
      (KKT.residualExtension h
        (run.point (k + 1) ω, run.multiplier (k + 1) ω) ^ 2)
  have hResidualSquare (k : ℕ) : AEMeasurable (residualSquare k) ℙ := by
    have hpair :
        AEMeasurable
          (fun ω ↦ (run.point (k + 1) ω, run.multiplier (k + 1) ω)) ℙ :=
      (run.aemeasurable_point (k + 1)).prodMk
        (run.aemeasurable_multiplier (k + 1))
    have hresidual :=
      (KKT.measurable_residualExtension h).comp_aemeasurable hpair
    exact hresidual.pow_const 2 |>.ennreal_ofReal
  have hglobal :
      AEMeasurable
        (fun output : ℕ × Ω ↦ residualSquare output.1 output.2)
        (p.toMeasure.prod ℙ) :=
    MeasureTheory.aemeasurable_from_prod_countable_right p.toMeasure ℙ residualSquare hResidualSquare
  have hpSupport : ∀ᵐ k ∂p.toMeasure, k ∈ s := by
    rw [ae_iff_of_countable]
    intro k hkMeasure
    by_contra hk
    have hk' : k ∉ Finset.Icc 1 (K - 1) := by
      simpa only [s] using hk
    have hpZero : p k = 0 := by
      simp only [p, LALM.StochasticRun.UniformOutput.indexLaw,
        PMF.uniformOnFinset_apply, ite_eq_right hk']
    have hsingleton : p.toMeasure {k} = p k :=
      PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k)
    exact hkMeasure (hsingleton.trans hpZero)
  have hpSupportLifted :
      ∀ᵐ output ∂p.toMeasure.prod ℙ, output.1 ∈ s :=
    (Measure.quasiMeasurePreserving_fst (μ := p.toMeasure) (ν := ℙ)).ae hpSupport
  have hrunSupportLifted :
      ∀ᵐ output ∂p.toMeasure.prod ℙ,
        ∀ k ∈ Finset.Icc 1 (K - 1),
          run.point (k + 1) output.2 ∈ h.region :=
    (Measure.quasiMeasurePreserving_snd (μ := p.toMeasure) (ν := ℙ)).ae h_support
  have hresidualEq :
      (fun output : ℕ × Ω ↦ ENNReal.ofReal
        (KKT.residual f c (run.point (output.1 + 1) output.2)
          (run.multiplier (output.1 + 1) output.2) ^ 2)) =ᵐ[p.toMeasure.prod ℙ]
        fun output ↦ residualSquare output.1 output.2 := by
    filter_upwards [hpSupportLifted, hrunSupportLifted] with output hk houtput
    have hk' : output.1 ∈ Finset.Icc 1 (K - 1) := by
      simpa only [s] using hk
    have hextension :
        KKT.residualExtension h
            (run.point (output.1 + 1) output.2,
              run.multiplier (output.1 + 1) output.2) =
          KKT.residual f c (run.point (output.1 + 1) output.2)
            (run.multiplier (output.1 + 1) output.2) :=
      KKT.residualExtension_eq h (houtput output.1 hk')
    simp only [residualSquare, hextension]
  have hpoint : UniformOutput.point run =
      fun output : ℕ × Ω ↦ run.point (output.1 + 1) output.2 := by
    funext output
    exact UniformOutput.point_apply run output
  have hmultiplier : UniformOutput.multiplier run =
      fun output : ℕ × Ω ↦ run.multiplier (output.1 + 1) output.2 := by
    funext output
    exact UniformOutput.multiplier_apply run output
  -- Expand the product integral and use the finite support of the uniform law.
  rw [hpoint, hmultiplier, LALM.StochasticRun.UniformOutput.measure,
    KKT.Stochastic.residualMeanSquare_def]
  change (∫⁻ output : ℕ × Ω,
    ENNReal.ofReal
      (KKT.residual f c (run.point (output.1 + 1) output.2)
        (run.multiplier (output.1 + 1) output.2) ^ 2)
      ∂p.toMeasure.prod ℙ) = _
  rw [lintegral_congr_ae hresidualEq]
  change (∫⁻ output : ℕ × Ω,
    residualSquare output.1 output.2 ∂p.toMeasure.prod ℙ) = _
  rw [lintegral_prod _ hglobal, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton p _ (MeasurableSet.singleton _)]
  have hp (k : ℕ) :
      p k = if k ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
    change (PMF.uniformOnFinset s _) k = _
    by_cases hk : k ∈ s
    · simp only [PMF.uniformOnFinset_apply, ite_eq_left hk]
    · simp only [PMF.uniformOnFinset_apply, ite_eq_right hk]
  have hsectionEq (k : ℕ) (hk : k ∈ s) :
      (∫⁻ ω, residualSquare k ω ∂ℙ) =
        KKT.Stochastic.residualMeanSquare ℙ f c
          (run.point (k + 1)) (run.multiplier (k + 1)) := by
    have hk' : k ∈ Finset.Icc 1 (K - 1) := by
      simpa only [s] using hk
    rw [KKT.Stochastic.residualMeanSquare_def]
    apply lintegral_congr_ae
    filter_upwards [h_support] with ω hω
    have hextension :
        KKT.residualExtension h
            (run.point (k + 1) ω, run.multiplier (k + 1) ω) =
          KKT.residual f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω) :=
      KKT.residualExtension_eq h (hω k hk')
    simp only [residualSquare, hextension]
  have hsumResidual :
      (∑ k ∈ s, ∫⁻ ω, residualSquare k ω ∂ℙ) =
        ∑ k ∈ s, KKT.Stochastic.residualMeanSquare ℙ f c
          (run.point (k + 1)) (run.multiplier (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hsectionEq k hk
  simp_rw [hp]
  rw [tsum_eq_sum (s := s)]
  · have hsum :
        (∑ k ∈ s, (∫⁻ ω, residualSquare k ω ∂ℙ) *
          (if k ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)) =
          ∑ k ∈ s,
            (∫⁻ ω, residualSquare k ω ∂ℙ) *
              (s.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_left hk]
    rw [hsum, ← Finset.sum_mul, hsumResidual]
    simp only [ENNReal.div_eq_inv_mul, mul_comm]
    dsimp only [s]
  · intro k hk
    rw [ite_eq_right hk, mul_zero]

/-- The corrected point selected at an independent
uniform successor index is almost-everywhere measurable. -/
theorem UniformOutput.aemeasurable_point
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K) :
    AEMeasurable (UniformOutput.point run)
      (LALM.StochasticRun.UniformOutput.measure K hK ℙ) := by
  -- Rewrite the opaque corrected selector through its owner computation theorem.
  have hpoint : UniformOutput.point run =
      fun output : ℕ × Ω ↦ run.point (output.1 + 1) output.2 := by
    funext output
    exact UniformOutput.point_apply run output
  rw [hpoint, LALM.StochasticRun.UniformOutput.measure]
  -- Assemble the countable family of measurable point sections on the product.
  exact MeasureTheory.aemeasurable_from_prod_countable_right
    (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure ℙ
    (fun k ↦ run.point (k + 1))
    (fun k ↦ run.aemeasurable_point (k + 1))

/-- The corrected multiplier selected at an
independent uniform successor index is almost-everywhere measurable. -/
theorem UniformOutput.aemeasurable_multiplier
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K) :
    AEMeasurable (UniformOutput.multiplier run)
      (LALM.StochasticRun.UniformOutput.measure K hK ℙ) := by
  -- Rewrite the opaque corrected selector through its owner computation theorem.
  have hmultiplier : UniformOutput.multiplier run =
      fun output : ℕ × Ω ↦ run.multiplier (output.1 + 1) output.2 := by
    funext output
    exact UniformOutput.multiplier_apply run output
  rw [hmultiplier, LALM.StochasticRun.UniformOutput.measure]
  -- Assemble the countable family of measurable multiplier sections on the product.
  exact MeasureTheory.aemeasurable_from_prod_countable_right
    (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure ℙ
    (fun k ↦ run.multiplier (k + 1))
    (fun k ↦ run.aemeasurable_multiplier (k + 1))

/-- With the corrected SPIDER schedule and an
almost-surely admissible prefix, the uniform output satisfies the corrected
inverse-iteration residual rate. -/
theorem UniformOutput.residualMeanSquare_le
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_admissible : run.IsAEAdmissiblePrefix K) :
    KKT.Stochastic.residualMeanSquare
        (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
        (UniformOutput.point run) (UniformOutput.multiplier run) ≤
      ENNReal.ofReal
        (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1)) := by
  -- Replace the almost-surely admissible run by a pathwise admissible version.
  obtain ⟨run', hrun'Admissible, hpointAE, hmultiplierAE, _, _⟩ :=
    h_admissible.exists_pathwiseVersion run K
  have hrunSupport :=
    UniformOutput.hasRegularOutputPoints_of_isAEAdmissiblePrefix
      run K h_admissible
  have hrun'Support :=
    UniformOutput.hasRegularOutputPoints_of_isAEAdmissiblePrefix
      run' K hrun'Admissible.isAE
  have hbatch := SPIDER.Correction.scheduledErrorStepCoefficient_le_half
    h oracle params K
  have herrorAverage :=
    averageGradientErrorMeanSquare_le_of_batchCoefficient
      run' K hK hrun'Admissible hbatch
  have hstepAverage :=
    averageBaseStepMeanSquare_le_of_batchCoefficient
      run' K hK hrun'Admissible hbatch
  rw [SPIDER.refreshBatchSize_coe K hK] at herrorAverage hstepAverage
  -- Remove the common horizon denominator from both averaged moment bounds.
  have hKreal : 0 < (K : ℝ) := by positivity
  have hKzero : (K : ℝ) ≠ 0 := hKreal.ne'
  have herrorTotalRaw := (div_le_iff₀ hKreal).mp herrorAverage
  have hstepTotalRaw := (div_le_iff₀ hKreal).mp hstepAverage
  have herrorTotal :
      (∑ k ∈ Finset.range K, run'.gradientErrorMeanSquare k) ≤
        errorAverageConstant h oracle params := by
    calc
      (∑ k ∈ Finset.range K, run'.gradientErrorMeanSquare k) ≤
          (2 * oracle.noiseLevel ^ 2 / K +
            initialStepBound h params / (errorStepConstant h params * K)) * K :=
        herrorTotalRaw
      _ = errorAverageConstant h oracle params := by
        rw [errorAverageConstant_def]
        field_simp [hKzero]
  have hstepTotal :
      (∑ k ∈ Finset.range K, run'.baseStepMeanSquare k) ≤
        stepAverageConstant h oracle params := by
    calc
      (∑ k ∈ Finset.range K, run'.baseStepMeanSquare k) ≤
          (2 * errorStepConstant h params * oracle.noiseLevel ^ 2 / K +
            2 * initialStepBound h params / K) * K := hstepTotalRaw
      _ = stepAverageConstant h oracle params := by
        rw [stepAverageConstant_def]
        field_simp [hKzero]
  -- Combine base-step and gradient-error moments into one nonnegative sequence.
  let a : ℕ → ℝ := fun k ↦
    run'.baseStepMeanSquare k + run'.gradientErrorMeanSquare k
  have ha (k : ℕ) : 0 ≤ a k := by
    exact add_nonneg (baseStepMeanSquare_nonneg run' k)
      (gradientErrorMeanSquare_nonneg run' k)
  have htotalRange :
      (∑ k ∈ Finset.range K, a k) ≤
        stepAverageConstant h oracle params + errorAverageConstant h oracle params := by
    rw [Finset.sum_add_distrib]
    exact add_le_add hstepTotal herrorTotal
  have hadjacent := Finset.sum_adjacent_le_two_mul_sum_range a K hK ha
  have hC := stochasticResidualConstant_nonneg h params
  -- Sum the fixed-index real residual majorants over adjacent moment pairs.
  have hrealSum :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run'.baseStepMeanSquare k + run'.baseStepMeanSquare (k - 1) +
            run'.gradientErrorMeanSquare k +
              run'.gradientErrorMeanSquare (k - 1))) ≤
        stochasticComplexityConstant h oracle params := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
        stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (run'.baseStepMeanSquare k + run'.baseStepMeanSquare (k - 1) +
            run'.gradientErrorMeanSquare k +
              run'.gradientErrorMeanSquare (k - 1))) =
          stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
            ∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [a]
        ring
      _ ≤ stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
            (2 * ∑ k ∈ Finset.range K, a k) :=
        mul_le_mul_of_nonneg_left hadjacent hC
      _ ≤ stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
            (2 * (stepAverageConstant h oracle params +
              errorAverageConstant h oracle params)) := by
        gcongr
      _ = stochasticComplexityConstant h oracle params := by
        rw [stochasticComplexityConstant_def]
        ring
  have htermNonneg (k : ℕ) (_hk : k ∈ Finset.Icc 1 (K - 1)) :
      0 ≤ stochasticResidualConstant h params.delta params.beta params.rho
        params.multiplierBound *
        (run'.baseStepMeanSquare k + run'.baseStepMeanSquare (k - 1) +
          run'.gradientErrorMeanSquare k +
            run'.gradientErrorMeanSquare (k - 1)) := by
    apply mul_nonneg hC
    exact add_nonneg
      (add_nonneg
        (add_nonneg (baseStepMeanSquare_nonneg run' k)
          (baseStepMeanSquare_nonneg run' (k - 1)))
        (gradientErrorMeanSquare_nonneg run' k))
      (gradientErrorMeanSquare_nonneg run' (k - 1))
  -- Lift every fixed-index bound to `ℝ≥0∞` and add the finite family.
  have hfixedSum :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.Stochastic.residualMeanSquare ℙ f c
          (run'.point (k + 1)) (run'.multiplier (k + 1))) ≤
        ENNReal.ofReal (stochasticComplexityConstant h oracle params) := by
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.Stochastic.residualMeanSquare ℙ f c
          (run'.point (k + 1)) (run'.multiplier (k + 1))) ≤
          ∑ k ∈ Finset.Icc 1 (K - 1), ENNReal.ofReal
            (stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound *
              (run'.baseStepMeanSquare k + run'.baseStepMeanSquare (k - 1) +
                run'.gradientErrorMeanSquare k +
                  run'.gradientErrorMeanSquare (k - 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkbounds := Finset.mem_Icc.mp hk
        have hklt : k < K := by omega
        exact fixedResidualMeanSquare_le run' hrun'Admissible hkbounds.1 hklt
      _ = ENNReal.ofReal
          (∑ k ∈ Finset.Icc 1 (K - 1),
            stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound *
              (run'.baseStepMeanSquare k + run'.baseStepMeanSquare (k - 1) +
                run'.gradientErrorMeanSquare k +
                  run'.gradientErrorMeanSquare (k - 1))) :=
        (ENNReal.ofReal_sum_of_nonneg htermNonneg).symm
      _ ≤ ENNReal.ofReal (stochasticComplexityConstant h oracle params) :=
        ENNReal.ofReal_le_ofReal hrealSum
  have hcard : (Finset.Icc 1 (K - 1)).card = K - 1 := by
    simp only [Nat.card_Icc]
    omega
  have hKnatOne : 1 < K := by omega
  have hKrealOne : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnatOne
  have hdenominator : 0 < (K : ℝ) - 1 := by
    linarith
  have hOneNonneg : (0 : ℝ) ≤ 1 := by norm_num
  -- Divide the finite residual total by the exact number of output indices.
  have hrun'Rate :
      KKT.Stochastic.residualMeanSquare
          (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
          (UniformOutput.point run') (UniformOutput.multiplier run') ≤
        ENNReal.ofReal
          (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1)) := by
    rw [UniformOutput.residualMeanSquare_eq_expect run' K hK hrun'Support, hcard,
      ENNReal.natCast_sub, Nat.cast_one]
    calc
      (∑ k ∈ Finset.Icc 1 (K - 1),
          KKT.Stochastic.residualMeanSquare ℙ f c
            (run'.point (k + 1)) (run'.multiplier (k + 1))) /
            ((K : ℝ≥0∞) - 1) ≤
          ENNReal.ofReal (stochasticComplexityConstant h oracle params) /
            ((K : ℝ≥0∞) - 1) :=
        ENNReal.div_le_div_right hfixedSum _
      _ = ENNReal.ofReal
          (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1)) := by
        rw [ENNReal.ofReal_div_of_pos hdenominator,
          ENNReal.ofReal_sub (K : ℝ) hOneNonneg,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  -- Return from the pathwise version using almost-everywhere residual invariance.
  have houtputEq :
      KKT.Stochastic.residualMeanSquare
          (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
          (UniformOutput.point run) (UniformOutput.multiplier run) =
        KKT.Stochastic.residualMeanSquare
          (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
          (UniformOutput.point run') (UniformOutput.multiplier run') := by
    rw [UniformOutput.residualMeanSquare_eq_expect run K hK hrunSupport,
      UniformOutput.residualMeanSquare_eq_expect run' K hK hrun'Support]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact residualMeanSquare_congr (hpointAE (k + 1)).symm
      (hmultiplierAE (k + 1)).symm
  exact houtputEq.trans_le hrun'Rate

/-- Measurable corrected outputs, the residual rate,
and the iteration threshold imply the stochastic approximate-pair certificate. -/
theorem UniformOutput.isApproximatePair_of_residualRate
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations :
      stochasticComplexityConstant h oracle params * ε⁻¹ ^ 2 ≤ (K : ℝ) - 1)
    (hpointMeasurable : AEMeasurable (UniformOutput.point run)
      (LALM.StochasticRun.UniformOutput.measure K hK ℙ))
    (hmultiplierMeasurable : AEMeasurable (UniformOutput.multiplier run)
      (LALM.StochasticRun.UniformOutput.measure K hK ℙ))
    (h_residualRate :
      KKT.Stochastic.residualMeanSquare
          (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
          (UniformOutput.point run) (UniformOutput.multiplier run) ≤
        ENNReal.ofReal
          (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1))) :
    KKT.Stochastic.IsApproximatePair
      (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c ε
      (UniformOutput.point run) (UniformOutput.multiplier run) := by
  -- Convert the iteration threshold into the real inverse-square rate.
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast ε_pos
  have hεzero : (ε : ℝ) ≠ 0 := hεreal.ne'
  have hKnatOne : 1 < K := by omega
  have hKrealOne : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnatOne
  have hdenominator : 0 < (K : ℝ) - 1 := by
    linarith
  have hrealRate :
      stochasticComplexityConstant h oracle params / ((K : ℝ) - 1) ≤
        (ε : ℝ) ^ 2 := by
    apply (div_le_iff₀ hdenominator).2
    calc
      stochasticComplexityConstant h oracle params =
          (stochasticComplexityConstant h oracle params * (ε : ℝ)⁻¹ ^ 2) *
            (ε : ℝ) ^ 2 := by
        field_simp [hεzero]
      _ ≤ ((K : ℝ) - 1) * (ε : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h_iterations (sq_nonneg (ε : ℝ))
      _ = (ε : ℝ) ^ 2 * ((K : ℝ) - 1) := by ring
  -- Transport the real rate once through `ENNReal.ofReal`.
  have hresidual :
      KKT.Stochastic.residualMeanSquare
          (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
          (UniformOutput.point run) (UniformOutput.multiplier run) ≤
        (ε : ℝ≥0∞) ^ 2 := by
    calc
      KKT.Stochastic.residualMeanSquare
          (LALM.StochasticRun.UniformOutput.measure K hK ℙ) f c
          (UniformOutput.point run) (UniformOutput.multiplier run) ≤
          ENNReal.ofReal
            (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1)) :=
        h_residualRate
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ 2) :=
        ENNReal.ofReal_le_ofReal hrealRate
      _ = (ε : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
  -- Supply the two output-measurability companions to the canonical constructor.
  exact KKT.Stochastic.IsApproximatePair.of_residualMeanSquare_le
    hpointMeasurable hmultiplierMeasurable hresidual

/-- With almost-sure corrected admissibility, the independent
uniform output at the corrected threshold is a stochastic `ε`-KKT pair. -/
theorem UniformOutput.isApproximatePair_of_iterationBound
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_admissible : run.IsAEAdmissiblePrefix K)
    (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations :
      stochasticComplexityConstant h oracle params * ε⁻¹ ^ 2 ≤ (K : ℝ) - 1) :
    KKT.Stochastic.IsApproximatePair
      (measure K hK ℙ) f c ε
      (UniformOutput.point run) (UniformOutput.multiplier run) := by
  refine UniformOutput.isApproximatePair_of_residualRate K hK run ε ε_pos
    h_iterations (UniformOutput.aemeasurable_point K hK run)
    (UniformOutput.aemeasurable_multiplier K hK run) ?_
  -- Apply the corrected telescoped-moment and uniform-averaging residual bound.
  exact UniformOutput.residualMeanSquare_le K hK run h_admissible

end StochasticRun

end LALM.Correction

end
