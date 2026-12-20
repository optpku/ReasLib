/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import ReasLib.MeasureTheory.Measure.Prod
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Localization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticRun
public import ReasLib.Optimization.EqualityConstrained.StochasticKKT
public import ReasLib.Probability.PMF.Uniform

import ReasLib.Probability.Distributions.Uniform.Finset

/-!
# Uniform output of a stochastic LALM run

For `K ≥ 2`, an index `k` is drawn uniformly from `1, …, K - 1`, independently
of the oracle samples. The output is the primal and multiplier pair at
iteration `k + 1`. When the selected points almost surely lie in the regularity
region, the expected squared KKT residual is the uniform average of the
fixed-index residual mean squares. The conditional version expresses the
residual mean square using the integral restricted to survival through `K`
and the inverse survival probability.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.StochasticRun.UniformOutput

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {Param : Type*} [coeff : PositivePenaltyParameters Param]
variable {params : Param} {Q B b : ℕ+}

/-- The uniform law on the output indices `1, …, K - 1`. -/
@[expose] noncomputable def indexLaw (K : ℕ) (hK : 2 ≤ K) : PMF ℕ :=
  PMF.uniformOnFinset (Finset.Icc 1 (K - 1))
    (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK))

/-- The output-index law is the canonical uniform law on `Finset.Icc 1 (K - 1)`. -/
theorem indexLaw_def (K : ℕ) (hK : 2 ≤ K) :
    indexLaw K hK =
      PMF.uniformOnFinset (Finset.Icc 1 (K - 1))
        (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK)) := rfl

/-- The product of the uniform selector law on `Finset.Icc 1 (K - 1)` and the
original stochastic-run measure. -/
@[expose] noncomputable def measure (K : ℕ) (hK : 2 ≤ K) (ℙ : Measure Ω) :
    Measure (ℕ × Ω) :=
  (indexLaw K hK).toMeasure.prod ℙ

/-- The uniform-output measure is the product of the finite uniform law and `ℙ`. -/
theorem measure_def (K : ℕ) (hK : 2 ≤ K) (ℙ : Measure Ω) :
    measure K hK ℙ =
      (PMF.uniformOnFinset (Finset.Icc 1 (K - 1))
        (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK))).toMeasure.prod ℙ := rfl

/-- A lower integral under the uniform output law, restricted to an event in
the run coordinate, is bounded by the average of its fixed-index lower integrals. -/
theorem setLIntegral_le_uniformAverage
    (K : ℕ) (hK : 2 ≤ K) (S : Set Ω) (g : ℕ × Ω → ℝ≥0∞) :
    (∫⁻ output in Set.univ ×ˢ S, g output ∂measure K hK ℙ) ≤
      (∑ k ∈ Finset.Icc 1 (K - 1), ∫⁻ ω in S, g (k, ω) ∂ℙ) /
        (Finset.Icc 1 (K - 1)).card := by
  rw [measure_def]
  exact setLIntegral_prod_uniformOfFinset_le (Finset.Icc 1 (K - 1))
    (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK)) ℙ S g

/-- The uniform-output product measure is a probability measure when the original measure is. -/
noncomputable instance isProbabilityMeasure (K : ℕ) (hK : 2 ≤ K) :
    IsProbabilityMeasure (measure K hK ℙ) := by
  change IsProbabilityMeasure ((indexLaw K hK).toMeasure.prod ℙ)
  infer_instance

variable {coeff}

/-- The selected stochastic primal point at the successor of the uniform index. -/
@[expose] def point (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b) :
    ℕ × Ω → EuclideanSpace ℝ (Fin n) :=
  fun output ↦ run.point (output.1 + 1) output.2

/-- The selected stochastic multiplier at the successor of the uniform index. -/
@[expose] def multiplier (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b) :
    ℕ × Ω → EuclideanSpace ℝ (Fin m) :=
  fun output ↦ run.multiplier (output.1 + 1) output.2

/-- The output point is the run point at the successor of the selected index. -/
theorem point_apply
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (output : ℕ × Ω) :
    point run output = run.point (output.1 + 1) output.2 := rfl

/-- The output multiplier is the run multiplier at the successor of the selected index. -/
theorem multiplier_apply
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (output : ℕ × Ω) :
    multiplier run output = run.multiplier (output.1 + 1) output.2 := rfl

/-- Every primal point selected at the successor of an index in `Finset.Icc 1 (K - 1)`
lies in the regularity region almost surely. -/
def HasRegularOutputPoints
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) : Prop :=
  ∀ᵐ ω ∂ℙ, ∀ k ∈ Finset.Icc 1 (K - 1), run.point (k + 1) ω ∈ h.region

/-- Almost-sure admissibility of the first `K` steps implies regularity of the
selected successor primal points. -/
theorem hasRegularOutputPoints_of_isAEAdmissiblePrefix
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (h_admissible : run.IsAEAdmissiblePrefix K) :
    HasRegularOutputPoints run K := by
  have hAdmissibleAE := (run.isAEAdmissiblePrefix_iff K).mp h_admissible
  filter_upwards [hAdmissibleAE] with ω hω
  intro k hk
  have hkBounds := Finset.mem_Icc.mp hk
  have hkLt : k < K := by
    omega
  exact hω k hkLt (right_mem_segment ℝ (run.point k ω) (run.point (k + 1) ω))

/-- The first product coordinate has the finite uniform law on the output range. -/
theorem index_hasLaw (K : ℕ) (hK : 2 ≤ K) :
    ProbabilityTheory.HasLaw (fun output : ℕ × Ω ↦ output.1)
      (indexLaw K hK).toMeasure (measure K hK ℙ) := by
  exact measurePreserving_fst.hasLaw

/-- The uniform selector is independent of the entire lifted oracle-sample family. -/
theorem index_indep_sample
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) :
    ProbabilityTheory.IndepFun
      (fun output : ℕ × Ω ↦ output.1)
      (fun output : ℕ × Ω ↦ fun ki : ℕ × ℕ ↦ run.sample ki.1 ki.2 output.2)
      (measure K hK ℙ) := by
  have hfamily :
      AEMeasurable
        (fun ω ↦ fun ki : ℕ × ℕ ↦ run.sample ki.1 ki.2 ω) ℙ :=
    AEMeasurable.of_eval fun ki ↦
      (run.hasLaw_sample ki.1 ki.2).aemeasurable
  change ProbabilityTheory.IndepFun
    (fun output : ℕ × Ω ↦ id output.1)
    (fun output : ℕ × Ω ↦
      (fun ω ↦ fun ki : ℕ × ℕ ↦ run.sample ki.1 ki.2 ω) output.2)
    ((indexLaw K hK).toMeasure.prod ℙ)
  exact ProbabilityTheory.indepFun_prod₀ measurable_id.aemeasurable hfamily

/-- The expected squared KKT residual of the uniform independent output pair. -/
@[expose] noncomputable def residualMeanSquare
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) : ℝ≥0∞ :=
  KKT.Stochastic.residualMeanSquare (measure K hK ℙ) f c
    (point run) (multiplier run)

/-- The output residual mean square is the canonical stochastic KKT residual mean square. -/
theorem residualMeanSquare_def
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) :
    residualMeanSquare run K hK =
      KKT.Stochastic.residualMeanSquare (measure K hK ℙ) f c
        (point run) (multiplier run) := rfl

/-- The product-law residual mean square equals the uniform finite expectation
of the fixed-index residual mean squares when the selected primal points lie in the
regularity region almost surely. -/
theorem residualMeanSquare_eq_expect
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (h_support : HasRegularOutputPoints run K) :
    residualMeanSquare run K hK =
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.Stochastic.residualMeanSquare ℙ f c
          (run.point (k + 1)) (run.multiplier (k + 1))) /
        (Finset.Icc 1 (K - 1)).card := by
  let s := Finset.Icc 1 (K - 1)
  let p := indexLaw K hK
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
    aemeasurable_from_prod_countable_right p.toMeasure ℙ residualSquare hResidualSquare
  have hpSupport : ∀ᵐ k ∂p.toMeasure, k ∈ s := by
    rw [ae_iff_of_countable]
    intro k hkMeasure
    by_contra hk
    have hk' : k ∉ Finset.Icc 1 (K - 1) := by
      simpa only [s] using hk
    have hpZero : p k = 0 := by
      simp only [p, indexLaw, PMF.uniformOnFinset_apply, ite_eq_right hk']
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
  rw [residualMeanSquare_def, KKT.Stochastic.residualMeanSquare_def]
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

/-- The squared KKT residual mean of the independent uniform output, conditioned
on survival of the underlying run through iteration `K`. -/
@[expose] noncomputable def conditionalResidualMeanSquare
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  KKT.Stochastic.residualMeanSquare
    (ProbabilityTheory.cond (measure K hK ℙ)
      (Set.univ ×ˢ Localization.survivalEvent run X K)) f c
    (point run) (multiplier run)

/-- The conditional output residual uses the product law conditioned on the lifted
survival event. -/
theorem conditionalResidualMeanSquare_def
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n))) :
    conditionalResidualMeanSquare run K hK X =
      KKT.Stochastic.residualMeanSquare
        (ProbabilityTheory.cond (measure K hK ℙ)
          (Set.univ ×ˢ Localization.survivalEvent run X K)) f c
        (point run) (multiplier run) := rfl

/-- The conditional residual mean square equals the survival-restricted product-law
integral multiplied by the inverse survival mass in `ℝ≥0∞`, including at zero mass. -/
theorem conditionalResidualMeanSquare_eq_inv_mul_setLIntegral
    (run : Trajectory h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n))) :
    conditionalResidualMeanSquare run K hK X =
      (ℙ (Localization.survivalEvent run X K))⁻¹ *
        ∫⁻ output in
            Set.univ ×ˢ Localization.survivalEvent run X K,
          ENNReal.ofReal
            (KKT.residual f c (point run output) (multiplier run output) ^ 2)
          ∂measure K hK ℙ := by
  rw [conditionalResidualMeanSquare_def,
    KKT.Stochastic.residualMeanSquare_def, ProbabilityTheory.cond,
    lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [measure_def, Measure.prod_prod, measure_univ, one_mul]

end LALM.StochasticRun.UniformOutput
