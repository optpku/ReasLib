/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.RandomMeasure.Poisson.Laplace
public import ReasLib.Probability.RandomMeasure.LawTransforms
import ReasLib.MeasureTheory.Measure.BoundedlyFiniteVague
import ReasLib.MeasureTheory.Function.TestFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poisson Laplace functionals on compactly supported tests

For a measurable image of a Poisson point process, the Laplace functional
on nonnegative continuous compactly supported tests is the exponential of
the integral of `exp (-f) - 1` against the image intensity, provided the
image samples are almost surely locally finite and the intensity is finite
on bounded measurable sets.

A boundedly finite random measure with this functional has the law of any
Poisson point process with that intensity. Compact support and local
finiteness allow the test integrals to be taken over the real numbers.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory Topology NNReal CompactlySupported

noncomputable section

universe u u' v w

namespace ProbabilityTheory

variable {Omega : Type u} [MeasurableSpace Omega]
variable {Omega' : Type u'} [MeasurableSpace Omega']
variable {E : Type v} [MeasurableSpace E]
variable {F : Type w} [MeasurableSpace F]

/-- An extended nonnegative random variable with a Poisson counting law is almost surely
a natural number. -/
private theorem ae_mem_natCastRange_of_hasLawPoissonCount
    {P : Measure Omega} {Z : Omega → ENNReal} {lam : NNReal}
    (hZ :
      HasLaw Z
        (Measure.map (fun n : ℕ ↦ (n : ENNReal)) (poissonMeasure lam))
        P) :
    ∀ᵐ ω ∂P, Z ω ∈ Set.range (fun n : ℕ ↦ (n : ENNReal)) := by
  let S : Set ENNReal := Set.range (fun n : ℕ ↦ (n : ENNReal))
  have hS_meas : MeasurableSet S := Set.Countable.measurableSet (Set.countable_range _)
  have hS_meas_fun : Measurable fun y : ENNReal ↦ y ∈ S :=
    measurableSet_setOf.mp hS_meas
  refine (hZ.ae_iff hS_meas_fun).2 ?_
  rw [MeasureTheory.ae_iff]
  have hCompl :
      (Measure.map (fun n : ℕ ↦ (n : ENNReal)) (poissonMeasure lam)) Sᶜ = 0 := by
    rw [Measure.map_apply (measurable_of_countable (fun n : ℕ ↦ (n : ENNReal))) hS_meas.compl]
    have hPreimage : (fun n : ℕ ↦ (n : ENNReal)) ⁻¹' Sᶜ = ∅ := by
      ext n
      simp [S]
    simp [hPreimage]
  exact hCompl

/-- The mass of a bounded measurable set of finite intensity in a Poisson point process
is almost surely a natural number. -/
private theorem ae_eval_mem_natCastRange_of_isPoissonPointProcess
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    {P : ProbabilityMeasure Omega} {μ : Measure F} {X : Omega → Measure F}
    (hX : IsPoissonPointProcess μ P X)
    {A : Set F} (hA : MeasurableSet A) (hA_bdd : Bornology.IsBounded A)
    (hA_finite : μ A ≠ ⊤) :
    ∀ᵐ ω ∂(P : Measure Omega), X ω A ∈ Set.range (fun n : ℕ ↦ (n : ENNReal)) := by
  rcases (ProbabilityTheory.isPoissonPointProcess_iff μ P X).1 hX with
    ⟨_, _, _, hX_poisson⟩
  exact ae_mem_natCastRange_of_hasLawPoissonCount (hX_poisson hA hA_bdd hA_finite)

/-- For a compactly supported nonnegative continuous test, finite mass on its support
identifies its extended Laplace kernel with the exponential of minus its real integral. -/
private theorem expNeg_lintegral_eq_exp_integral_of_support_lt_top
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (f : CompactlySupportedContinuousMap F NNReal) {ν : Measure F}
    (hν : ν (tsupport f) < ∞) :
    PoissonPointProcess.expNeg (∫⁻ y, (f y : ℝ≥0∞) ∂ν) =
      Real.exp (-∫ y, (f y : ℝ) ∂ν) := by
  let K : Set F := tsupport f
  let νK : BoundedlyFiniteMeasure F :=
    ⟨ν.restrict K, fun A hA hA_bdd ↦ by
      rw [Measure.restrict_apply hA]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hν⟩
  have hsupportENN :
      Function.support (fun y : F ↦ (f y : ℝ≥0∞)) ⊆ K := by
    intro y hy
    exact subset_tsupport f (by simpa using hy)
  have hindicator :
      Set.indicator K (fun y : F ↦ (f y : ℝ)) = fun y ↦ (f y : ℝ) := by
    funext y
    by_cases hy : y ∈ K
    · simp [hy]
    · have hfy : f y = 0 := by
        by_contra hfy
        exact hy (subset_tsupport f hfy)
      simp [Set.indicator, hy, hfy]
  have hlintegral_restrict :
      ∫⁻ y, (f y : ℝ≥0∞) ∂(νK : Measure F) =
        ∫⁻ y, (f y : ℝ≥0∞) ∂ν := by
    -- Proof comment: the `ENNReal` test function vanishes off `tsupport f`, so restriction to the
    -- support does not change its lower integral.
    change (∫⁻ y in K, (f y : ℝ≥0∞) ∂ν) = _
    exact setLIntegral_eq_of_support_subset hsupportENN
  have hintegral_restrict :
      ∫ y, (f y : ℝ) ∂(νK : Measure F) = ∫ y, (f y : ℝ) ∂ν := by
    -- Proof comment: the real-valued test function also vanishes off `tsupport f`, so the
    -- restricted and unrestricted integrals coincide.
    calc
      ∫ y, (f y : ℝ) ∂(νK : Measure F) = ∫ y in K, (f y : ℝ) ∂ν := by
          rfl
      _ = ∫ y, Set.indicator K (fun y : F ↦ (f y : ℝ)) y ∂ν := by
            symm
            rw [integral_indicator (isClosed_tsupport f).measurableSet]
      _ = ∫ y, (f y : ℝ) ∂ν := by
            simp [hindicator]
  have hnonneg :
      0 ≤ BoundedlyFiniteMeasure.nonnegativeVagueIntegral f νK := by
    rw [BoundedlyFiniteMeasure.nonnegativeVagueIntegral_apply]
    exact integral_nonneg fun y ↦ NNReal.coe_nonneg (f y)
  have hnonneg_ae :
      0 ≤ᵐ[(νK : Measure F)] f.toReal := by
    exact Filter.Eventually.of_forall fun y ↦ by
      simp
  have hofReal :
      ENNReal.ofReal (BoundedlyFiniteMeasure.nonnegativeVagueIntegral f νK) =
        ∫⁻ y, (f y : ℝ≥0∞) ∂(νK : Measure F) := by
    -- On the boundedly finite restriction, the real and `ENNReal` integrals agree.
    simpa [BoundedlyFiniteMeasure.nonnegativeVagueIntegral_apply] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrable_vagueTest νK f.toReal) hnonneg_ae)
  calc
    PoissonPointProcess.expNeg (∫⁻ y, (f y : ℝ≥0∞) ∂ν)
        = PoissonPointProcess.expNeg (∫⁻ y, (f y : ℝ≥0∞) ∂(νK : Measure F)) := by
            rw [hlintegral_restrict]
    _ = PoissonPointProcess.expNeg (ENNReal.ofReal (BoundedlyFiniteMeasure.nonnegativeVagueIntegral f νK)) := by
          rw [hofReal.symm]
    _ = Real.exp (-BoundedlyFiniteMeasure.nonnegativeVagueIntegral f νK) := by
          rw [PoissonPointProcess.expNeg, if_neg (by simp), ENNReal.toReal_ofReal hnonneg]
    _ = Real.exp (-∫ y, (f y : ℝ) ∂ν) := by
          rw [BoundedlyFiniteMeasure.nonnegativeVagueIntegral_apply, hintegral_restrict]

/-- The continuous scalar map taking `r` to `1 - exp (-r)`. -/
private noncomputable def oneSubExpNegContinuousMap : C(ℝ, ℝ) where
  toFun r := 1 - Real.exp (-r)
  continuous_toFun := continuous_const.sub (Real.continuous_exp.comp continuous_neg)

/-- The compactly supported nonnegative test obtained by applying `1 - exp (-·)` pointwise. -/
private noncomputable def oneSubExpNegTestFunction
    [TopologicalSpace F]
    (f : CompactlySupportedContinuousMap F NNReal) :
    CompactlySupportedContinuousMap F NNReal :=
  (f.toReal.compLeft oneSubExpNegContinuousMap).nnrealPart

/-- Evaluation of the compactly supported exponent test gives the nonnegative part of
`1 - exp (-f y)`. -/
@[simp] private theorem oneSubExpNegTestFunction_apply
    [TopologicalSpace F]
    (f : CompactlySupportedContinuousMap F NNReal) (y : F) :
    oneSubExpNegTestFunction f y = Real.toNNReal (1 - Real.exp (-(f y : ℝ))) := by
  -- Proof comment: `compLeft` applies the continuous scalar map to `f.toReal`, and `nnrealPart`
  -- then keeps the nonnegative value unchanged.
  change Real.toNNReal ((f.toReal.compLeft oneSubExpNegContinuousMap) y) =
    Real.toNNReal (1 - Real.exp (-(f y : ℝ)))
  rw [CompactlySupportedContinuousMap.coe_compLeft
    (g := oneSubExpNegContinuousMap) (by simp [oneSubExpNegContinuousMap]) f.toReal]
  simp [oneSubExpNegContinuousMap]

/-- As a real number the exponent test has value `1 - exp (-f y)`. -/
@[simp] private theorem oneSubExpNegTestFunction_coe_apply
    [TopologicalSpace F]
    (f : CompactlySupportedContinuousMap F NNReal) (y : F) :
    ((oneSubExpNegTestFunction f y : NNReal) : ℝ) =
      1 - Real.exp (-(f y : ℝ)) := by
  have hExpLeOne : Real.exp (-(f y : ℝ)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hfy : 0 ≤ (f y : ℝ) := NNReal.coe_nonneg _
    linarith
  have hNonneg : 0 ≤ 1 - Real.exp (-(f y : ℝ)) := by
    linarith
  -- Proof comment: the `Real.toNNReal` introduced by `nnrealPart` is transparent on the
  -- nonnegative exponent value.
  simp [oneSubExpNegTestFunction_apply, hNonneg]

/-- On an intensity finite on bounded measurable sets, the extended Poisson exponent
of a compactly supported test gives the exponential of the corresponding real integral. -/
private theorem oneSubExpNeg_laplace
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (ν : Measure F)
    (hνFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        ν A ≠ ⊤)
    (f : CompactlySupportedContinuousMap F NNReal) :
    PoissonPointProcess.expNeg
        (∫⁻ y, ((oneSubExpNegTestFunction f y : NNReal) : ℝ≥0∞)
          ∂ν) =
      Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν) := by
  have hSupportFinite :
      ν (tsupport (oneSubExpNegTestFunction f)) < ∞ := by
    -- Proof comment: the bounded-set finiteness hypothesis applies to the compact support of the
    -- packaged exponent test function.
    refine lt_top_iff_ne_top.mpr ?_
    exact hνFinite
      (isClosed_tsupport (oneSubExpNegTestFunction f)).measurableSet
      (oneSubExpNegTestFunction f).hasCompactSupport.isCompact.isBounded
  have hIntegralExponent :
      ∫ y, ((oneSubExpNegTestFunction f y : NNReal) : ℝ) ∂ν =
        -∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν := by
    -- Proof comment: the packaged exponent is exactly `-(exp(-f)-1)` pointwise.
    calc
      ∫ y, ((oneSubExpNegTestFunction f y : NNReal) : ℝ) ∂ν
          = ∫ y, (1 - Real.exp (-(f y : ℝ))) ∂ν := by
              refine integral_congr_ae ?_
              exact Filter.Eventually.of_forall fun y ↦ oneSubExpNegTestFunction_coe_apply f y
      _ = ∫ y, (-(Real.exp (-(f y : ℝ)) - 1)) ∂ν := by
            congr 1
            ext y
            ring
      _ = -∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν := by
            rw [integral_neg]
  -- Proof comment: the `ENNReal` exponent becomes the desired real exponential once the support
  -- finiteness and single-measure normalization are in place.
  calc
    PoissonPointProcess.expNeg
        (∫⁻ y, ((oneSubExpNegTestFunction f y : NNReal) : ℝ≥0∞)
          ∂ν)
        = Real.exp
            (-∫ y, ((oneSubExpNegTestFunction f y : NNReal) : ℝ)
              ∂ν) := by
              exact
                expNeg_lintegral_eq_exp_integral_of_support_lt_top
                  (oneSubExpNegTestFunction f) hSupportFinite
    _ = Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν) := by
          rw [hIntegralExponent]
          ring_nf

/-- The image of a Poisson point process under a measurable map has the Poisson
Laplace functional for nonnegative compactly supported continuous tests, with exponent
given by the image intensity. The image samples are assumed locally finite almost surely
and the image intensity is finite on bounded measurable sets. -/
theorem PoissonPointProcess.compactLaplace_map
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (ν : Measure E) (X : Omega → Measure E)
    (hX : IsPoissonPointProcess ν P X) (φ : E → F) (hφ : Measurable φ)
    (hLocal : ∀ᵐ ω ∂(P : Measure Omega), IsLocallyFiniteMeasure ((X ω).map φ))
    (hνFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A → (ν.map φ) A ≠ ⊤)
    (f : CompactlySupportedContinuousMap F NNReal) :
    ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂(X ω).map φ) ∂(P : Measure Omega) =
      Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν.map φ) := by
  let g : F → ℝ≥0∞ := fun y ↦ (f y : ℝ≥0∞)
  have hg : Measurable g := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have hLeft :
      (fun ω ↦ PoissonPointProcess.expNeg (∫⁻ z, g (φ z) ∂X ω)) =ᵐ[(P : Measure Omega)]
        fun ω ↦ Real.exp (-∫ y, (f y : ℝ) ∂(X ω).map φ) := by
    filter_upwards [hLocal] with ω hω
    rw [← MeasureTheory.lintegral_map (μ := X ω) hg hφ]
    have hSupportFinite : ((X ω).map φ) (tsupport f) < ∞ :=
      @IsCompact.measure_lt_top F _ _ ((X ω).map φ)
        (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ _ hω)
        _ f.hasCompactSupport.isCompact
    exact expNeg_lintegral_eq_exp_integral_of_support_lt_top f hSupportFinite
  have hRaw := PoissonPointProcess.laplaceFunctional P ν X hX (fun z ↦ g (φ z)) (hg.comp hφ)
  have hIntegrand (y : F) :
      (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y)) =
        (oneSubExpNegTestFunction f y : ℝ≥0∞) := by
    have hExp : PoissonPointProcess.expNeg (g y) = Real.exp (-(f y : ℝ)) := by
      change PoissonPointProcess.expNeg (f y : ℝ≥0∞) = _
      simp [PoissonPointProcess.expNeg]
    have hExpNonneg : 0 ≤ Real.exp (-(f y : ℝ)) := Real.exp_nonneg _
    have hExpLeOne : Real.exp (-(f y : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))
    have hNonneg : 0 ≤ 1 - Real.exp (-(f y : ℝ)) := sub_nonneg.mpr hExpLeOne
    calc
      (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y))
          = ENNReal.ofReal 1 - ENNReal.ofReal (Real.exp (-(f y : ℝ))) := by
              rw [hExp]
              simp
      _ = ENNReal.ofReal (1 - Real.exp (-(f y : ℝ))) :=
        (ENNReal.ofReal_sub 1 hExpNonneg).symm
      _ = (oneSubExpNegTestFunction f y : ℝ≥0∞) := by
        rw [oneSubExpNegTestFunction_apply]
        simpa [Real.toNNReal_of_nonneg hNonneg] using ENNReal.ofReal_eq_coe_nnreal hNonneg
  have hExponentMeas : Measurable fun y ↦ (oneSubExpNegTestFunction f y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (oneSubExpNegTestFunction f).continuous.measurable
  simp only [hIntegrand, ← MeasureTheory.lintegral_map (μ := ν) hExponentMeas hφ] at hRaw
  exact (integral_congr_ae hLeft).symm.trans (hRaw.trans (oneSubExpNeg_laplace _ hνFinite f))

/-- A boundedly finite random measure whose integrals against nonnegative compactly
supported continuous tests have the Poisson Laplace functional of the target intensity
has the law of any Poisson point process of that intensity. -/
theorem law_eq_poisson_of_compactLaplace
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (ν : Measure F)
    (Xkappa : Omega → Measure F) (hXkappa : IsRandomMeasure P Xkappa)
    (hXkappaBF : IsBoundedlyFiniteRandomMeasure P Xkappa)
    (hLaplace :
      ∀ f : CompactlySupportedContinuousMap F NNReal,
        ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂Xkappa ω) ∂(P : Measure Omega) =
          Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν))
    (hMuKappaFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        ν A ≠ ⊤)
    (P' : ProbabilityMeasure Omega') (Y : Omega' → Measure F)
    (hY : IsPoissonPointProcess ν P' Y) :
    P.map hXkappa.1.aemeasurable =
      poissonPointProcessLaw ν P' Y hY := by
  rcases isEmpty_or_nonempty F with hF | hF
  · have hXzero :
        (fun ω ↦ Xkappa ω) =ᵐ[(P : Measure Omega)] fun _ ↦ (0 : Measure F) :=
      Filter.Eventually.of_forall fun ω ↦ @Measure.eq_zero_of_isEmpty F hF _ (Xkappa ω)
    have hYzero :
        (fun ω ↦ Y ω) =ᵐ[(P' : Measure Omega')] fun _ ↦ (0 : Measure F) :=
      Filter.Eventually.of_forall fun ω ↦ @Measure.eq_zero_of_isEmpty F hF _ (Y ω)
    -- Proof comment: on the empty mark space every sample measure is the zero measure, so both
    -- pushforward laws collapse to the same Dirac mass at `0`.
    rw [poissonPointProcessLaw_def]
    ext A hA
    change (P.map hXkappa.1.aemeasurable : Measure (Measure F)) A =
      (P'.map hY.1.1.aemeasurable : Measure (Measure F)) A
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_congr hXzero, Measure.map_congr hYzero]
    simp [Measure.map_const]
  · obtain ⟨x0⟩ := hF
    have hXkappaBallFinite :
        ∀ n : ℕ, ∀ᵐ ω ∂(P : Measure Omega),
          Xkappa ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞ := by
      intro n
      -- Proof comment: the boundedly finite hypothesis applies to every centered ball.
      exact hXkappaBF.2 _ Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    rcases
      BoundedlyFiniteMeasure.exists_measurable_representative
        hXkappaBF.1 x0 hXkappaBallFinite with
      ⟨Xbf, hXbfMeas, hXbfCoe⟩
    have hYBallFinite :
        ∀ n : ℕ, ∀ᵐ ω ∂(P' : Measure Omega'),
          Y ω (Metric.ball x0 ((n : ℝ) + 1)) < ∞ := by
      intro n
      have hNatCast :
          ∀ᵐ ω ∂(P' : Measure Omega'),
            Y ω (Metric.ball x0 ((n : ℝ) + 1)) ∈ Set.range (fun m : ℕ ↦ (m : ENNReal)) :=
        ae_eval_mem_natCastRange_of_isPoissonPointProcess
          hY Metric.isOpen_ball.measurableSet Metric.isBounded_ball
          (hMuKappaFinite Metric.isOpen_ball.measurableSet Metric.isBounded_ball)
      -- Proof comment: count-valued evaluations are automatically finite.
      filter_upwards [hNatCast] with ω hω
      rcases hω with ⟨m, hm⟩
      rw [← hm]
      simp
    rcases
      BoundedlyFiniteMeasure.exists_measurable_representative
        hY.1.1 x0 hYBallFinite with
      ⟨Ybf, hYbfMeas, hYbfCoe⟩
    let PXbf : ProbabilityMeasure (BoundedlyFiniteMeasure F) :=
      P.map hXbfMeas.aemeasurable
    let PYbf : ProbabilityMeasure (BoundedlyFiniteMeasure F) :=
      P'.map hYbfMeas.aemeasurable
    have hLaplaceEq :
        ∀ f : CompactlySupportedContinuousMap F NNReal,
          BoundedlyFiniteMeasure.laplaceTransform PXbf f =
            BoundedlyFiniteMeasure.laplaceTransform PYbf f := by
      intro f
      have hKernelMeas :
          Measurable fun ν : BoundedlyFiniteMeasure F ↦
            Real.exp (-BoundedlyFiniteMeasure.nonnegativeVagueIntegral f ν) := by
        exact Real.measurable_exp.comp (measurable_nonnegativeVagueIntegral f).neg
      have hXbfEval :
          BoundedlyFiniteMeasure.laplaceTransform PXbf f =
            ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂Xkappa ω) ∂(P : Measure Omega) := by
        -- Proof comment: push the boundedly finite law back to `P` and then use the almost-sure
        -- coercion equality of the representative.
        rw [BoundedlyFiniteMeasure.laplaceTransform_def, ProbabilityMeasure.toMeasure_map]
        rw [integral_map hXbfMeas.aemeasurable hKernelMeas.aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [hXbfCoe] with ω hω
        simp [BoundedlyFiniteMeasure.nonnegativeVagueIntegral_apply, hω]
      have hYbfEval :
          BoundedlyFiniteMeasure.laplaceTransform PYbf f =
            ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂Y ω) ∂(P' : Measure Omega') := by
        -- Proof comment: the same representative pushforward argument identifies the boundedly
        -- finite Poisson law with the original process on the sample side.
        rw [BoundedlyFiniteMeasure.laplaceTransform_def, ProbabilityMeasure.toMeasure_map]
        rw [integral_map hYbfMeas.aemeasurable hKernelMeas.aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [hYbfCoe] with ω hω
        simp [BoundedlyFiniteMeasure.nonnegativeVagueIntegral_apply, hω]
      have hYLocal : ∀ᵐ ω ∂(P' : Measure Omega'), IsLocallyFiniteMeasure ((Y ω).map id) := by
        simpa only [Measure.map_id] using hY.1.2
      have hνFinite ⦃A : Set F⦄ (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
          (ν.map id) A ≠ ⊤ := by
        rw [Measure.map_id]
        exact hMuKappaFinite hA hAb
      have hYFormula :
          ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂Y ω) ∂(P' : Measure Omega') =
            Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν) := by
        simpa only [Measure.map_id] using
          PoissonPointProcess.compactLaplace_map P' ν Y hY id measurable_id hYLocal hνFinite f
      calc
        BoundedlyFiniteMeasure.laplaceTransform PXbf f
            = ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂Xkappa ω) ∂(P : Measure Omega) := hXbfEval
        _ = Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂ν) := hLaplace f
        _ = ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂Y ω) ∂(P' : Measure Omega') := hYFormula.symm
        _ = BoundedlyFiniteMeasure.laplaceTransform PYbf f := hYbfEval.symm
    have hLawBF :
        PXbf = PYbf :=
      (BoundedlyFiniteMeasure.law_eq_iff_laplaceTransform_eq PXbf PYbf).2 hLaplaceEq
    have hXMeasureLaw :
        Measure.map (fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F))
            (PXbf : Measure (BoundedlyFiniteMeasure F)) =
          (P.map hXkappa.1.aemeasurable : Measure (Measure F)) :=
      BoundedlyFiniteMeasure.map_representative_law
        hXkappa.1 hXbfMeas hXbfCoe
    have hYMeasureLaw :
        Measure.map (fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F))
            (PYbf : Measure (BoundedlyFiniteMeasure F)) =
          (P'.map hY.1.1.aemeasurable : Measure (Measure F)) :=
      BoundedlyFiniteMeasure.map_representative_law
        hY.1.1 hYbfMeas hYbfCoe
    have hMeasureBF :
        (PXbf : Measure (BoundedlyFiniteMeasure F)) =
          (PYbf : Measure (BoundedlyFiniteMeasure F)) := by
      simpa using congrArg
        (fun q : ProbabilityMeasure (BoundedlyFiniteMeasure F) =>
          (q : Measure (BoundedlyFiniteMeasure F)))
        hLawBF
    -- Proof comment: once the boundedly finite representative laws agree, coercing them back to
    -- `Measure F` recovers the original measure-valued laws.
    rw [poissonPointProcessLaw_def]
    ext A hA
    change (P.map hXkappa.1.aemeasurable : Measure (Measure F)) A =
      (P'.map hY.1.1.aemeasurable : Measure (Measure F)) A
    calc
      (P.map hXkappa.1.aemeasurable : Measure (Measure F)) A
          = Measure.map (fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F))
              (PXbf : Measure (BoundedlyFiniteMeasure F)) A := by
                rw [hXMeasureLaw]
      _ = Measure.map (fun ν : BoundedlyFiniteMeasure F ↦ (ν : Measure F))
            (PYbf : Measure (BoundedlyFiniteMeasure F)) A := by
              rw [hMeasureBF]
      _ = (P'.map hY.1.1.aemeasurable : Measure (Measure F)) A := by
            rw [hYMeasureLaw]

end ProbabilityTheory
