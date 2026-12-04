/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.RandomMeasure.Poisson.CompactLaplace
public import ReasLib.Probability.Kernel.MeasureComp
import ReasLib.MeasureTheory.Function.TestFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mark projection of Poisson point processes

A kernel-colored realization is witnessed by a Poisson point process on the
product of the base and mark spaces. Its first marginal agrees almost surely
with the base process, and its second marginal is the colored measure. The
projection preserves the combined multiplicity of points with the same mark.

The projected intensity is obtained by integrating the marking kernel
against the base intensity. If it is finite on bounded measurable mark
sets, the projection is a random measure with the Poisson law of that
intensity, as shown by its Laplace functional.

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

/-- The Laplace functional of the law of a kernel-colored random measure has the
iterated Poisson exponent obtained by integrating over each kernel row and then the intensity. -/
@[expose]
def HasKernelColoredLaplaceTransform
    [TopologicalSpace F] [OpensMeasurableSpace F] [BorelSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E)
    (kappa : Kernel E F) [IsMarkovKernel kappa] (Xkappa : Omega → Measure F)
    (hXkappa : IsRandomMeasure P Xkappa) : Prop :=
  ∀ f : CompactlySupportedContinuousMap F NNReal,
    (∫ nu, Real.exp (-∫ y, (f y : ℝ) ∂nu)
      ∂(P.map hXkappa.1.aemeasurable : Measure (Measure F))) =
      Real.exp (∫ x, ∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂kappa x ∂mu)

/-- The kernel-colored Laplace predicate is equivalent to the iterated exponential formula
for every nonnegative compactly supported continuous test. -/
theorem hasKernelColoredLaplaceTransform_iff
    [TopologicalSpace F] [OpensMeasurableSpace F] [BorelSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) [IsMarkovKernel kappa]
    (Xkappa : Omega → Measure F) (hXkappa : IsRandomMeasure P Xkappa) :
    HasKernelColoredLaplaceTransform P mu kappa Xkappa hXkappa ↔
      ∀ f : CompactlySupportedContinuousMap F NNReal,
        (∫ nu, Real.exp (-∫ y, (f y : ℝ) ∂nu)
          ∂(P.map hXkappa.1.aemeasurable : Measure (Measure F))) =
          Real.exp (∫ x, ∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂kappa x ∂mu) := by
  -- Proof comment: this theorem only unfolds the defining predicate.
  rfl

/-- The mark projection of a measure-valued process on `E × F` is its pointwise second
marginal. Atoms with identical marks contribute their full combined multiplicity. -/
@[expose]
noncomputable def kernelColoredRandomMeasure
    (Xi : Omega → Measure (E × F)) : Omega → Measure F :=
  fun ω ↦ (Xi ω).snd

/-- Taking the mark projection of a random measure gives a measurable measure-valued map. -/
theorem measurable_kernelColoredRandomMeasure
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (Xi : Omega → Measure (E × F))
    (hXi : IsRandomMeasure P Xi) :
    Measurable (kernelColoredRandomMeasure Xi) := by
  -- Proof comment: `kernelColoredRandomMeasure Xi` is the composition of `Xi` with the measurable
  -- marginal map `ρ ↦ ρ.snd`.
  unfold kernelColoredRandomMeasure Measure.snd
  exact (Measure.measurable_map Prod.snd measurable_snd).comp hXi.measurable

/-- The mass of a measurable mark set under the mark projection is a measurable extended
nonnegative random variable. -/
theorem measurable_kernelColoredRandomMeasure_apply
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (Xi : Omega → Measure (E × F))
    (hXi : IsRandomMeasure P Xi) {A : Set F} (hA : MeasurableSet A) :
    Measurable fun ω ↦ kernelColoredRandomMeasure Xi ω A := by
  -- Proof comment: measurable-set evaluation is measurable on the measure-valued target, so
  -- compose it with the measurable projection owner `ω ↦ (Xi ω).snd`.
  exact (Measure.measurable_coe hA).comp (measurable_kernelColoredRandomMeasure P Xi hXi)

/-- The projected mass of a measurable mark set has the Poisson Laplace transform with
parameter equal to its mass under the kernel-composed intensity. -/
theorem kernelColoredRandomMeasure_apply_laplace
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) [SigmaFinite mu]
    (kappa : Kernel E F) [IsMarkovKernel kappa]
    (Xi : Omega → Measure (E × F))
    (hXi : IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi)
    {A : Set F} (hA : MeasurableSet A) (t : ENNReal) :
    ∫ ω, PoissonPointProcess.expNeg (t * kernelColoredRandomMeasure Xi ω A) ∂(P : Measure Omega) =
      PoissonPointProcess.expNeg ((1 - ENNReal.ofReal (PoissonPointProcess.expNeg t)) * (kappa ∘ₘ mu) A) := by
  let f : NonnegativeMeasurableFunction (E × F) :=
    ⟨Set.indicator (Prod.snd ⁻¹' A) (fun _ ↦ t),
      measurable_const.indicator (measurable_snd hA)⟩
  have hLintegral :
      (fun ω ↦ ∫⁻ z, f z ∂Xi ω) =
        (fun ω ↦ t * kernelColoredRandomMeasure Xi ω A) := by
    funext ω
    -- Proof comment: the test function is the constant `t` on the mark cylinder
    -- `Prod.snd ⁻¹' A`, so its lower integral is `t` times the projected mass of `A`.
    change
      ∫⁻ z, Set.indicator (Prod.snd ⁻¹' A) (fun _ ↦ t) z ∂Xi ω =
        t * kernelColoredRandomMeasure Xi ω A
    rw [lintegral_indicator_const (measurable_snd hA)]
    rw [kernelColoredRandomMeasure, Measure.snd_apply hA]
  have hExponent :
      ∫⁻ z, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (f z)) ∂(mu ⊗ₘ kappa) =
        (1 - ENNReal.ofReal (PoissonPointProcess.expNeg t)) * (kappa ∘ₘ mu) A := by
    -- Proof comment: the Laplace exponent vanishes off the mark cylinder and is constant on it,
    -- so only the projected intensity mass `(μκ)(A)` remains.
    change
      ∫⁻ z,
        (1 : ℝ≥0∞) -
          ENNReal.ofReal
            (PoissonPointProcess.expNeg (Set.indicator (Prod.snd ⁻¹' A) (fun _ ↦ t) z)) ∂(mu ⊗ₘ kappa) =
        (1 - ENNReal.ofReal (PoissonPointProcess.expNeg t)) * (kappa ∘ₘ mu) A
    have hIntegrand :
        (fun z : E × F ↦
          (1 : ℝ≥0∞) -
            ENNReal.ofReal
              (PoissonPointProcess.expNeg (Set.indicator (Prod.snd ⁻¹' A) (fun _ ↦ t) z))) =
          Set.indicator (Prod.snd ⁻¹' A) (fun _ ↦ 1 - ENNReal.ofReal (PoissonPointProcess.expNeg t)) := by
      funext z
      by_cases hz : z ∈ Prod.snd ⁻¹' A
      · simp [Set.indicator, hz]
      · simp [Set.indicator, hz, PoissonPointProcess.expNeg]
    rw [hIntegrand, lintegral_indicator_const (measurable_snd hA)]
    rw [← Measure.snd_apply hA, Measure.snd_compProd]
  have hRaw :
      ∫ ω, PoissonPointProcess.expNeg (∫⁻ z, f z ∂Xi ω) ∂(P : Measure Omega) =
        PoissonPointProcess.expNeg
          (∫⁻ z, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (f z)) ∂(mu ⊗ₘ kappa)) := by
    exact PoissonPointProcess.laplaceFunctional P (mu ⊗ₘ kappa) Xi hXi f f.2
  have hLeft :
      (fun ω ↦ PoissonPointProcess.expNeg (∫⁻ z, f z ∂Xi ω)) =
        (fun ω ↦ PoissonPointProcess.expNeg (t * kernelColoredRandomMeasure Xi ω A)) := by
    funext ω
    exact congrArg PoissonPointProcess.expNeg (congrArg (fun g ↦ g ω) hLintegral)
  calc
    ∫ ω, PoissonPointProcess.expNeg (t * kernelColoredRandomMeasure Xi ω A) ∂(P : Measure Omega)
        = ∫ ω, PoissonPointProcess.expNeg (∫⁻ z, f z ∂Xi ω) ∂(P : Measure Omega) := by
            rw [hLeft]
    _ = PoissonPointProcess.expNeg
          (∫⁻ z, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (f z)) ∂(mu ⊗ₘ kappa)) := hRaw
    _ = PoissonPointProcess.expNeg ((1 - ENNReal.ofReal (PoissonPointProcess.expNeg t)) * (kappa ∘ₘ mu) A) := by
          rw [hExponent]

/-- A bounded measurable mark set with finite mass under the kernel-composed intensity
has almost surely finite mass under the mark projection. -/
theorem kernelColoredRandomMeasure_apply_lt_top_ae
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) [SigmaFinite mu]
    (kappa : Kernel E F) [IsMarkovKernel kappa]
    (Xi : Omega → Measure (E × F))
    (hXi : IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi)
    {A : Set F} (hA : MeasurableSet A) (hA_bdd : Bornology.IsBounded A)
    (hMuKappaFinite : (kappa ∘ₘ mu) A ≠ ⊤) :
    ∀ᵐ ω ∂(P : Measure Omega), kernelColoredRandomMeasure Xi ω A < ⊤ := by
  let Y : Omega → ℝ≥0∞ := fun ω ↦ kernelColoredRandomMeasure Xi ω A
  let B : Set Omega := {ω | Y ω < ⊤}
  have hYMeas : Measurable Y :=
    measurable_kernelColoredRandomMeasure_apply P Xi hXi.1 hA
  have hLeft :
      Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω, PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω)
          ∂(P : Measure Omega))
        Filter.atTop (nhds ((P : Measure Omega) B).toReal) := by
    simpa [Y, B] using
      PoissonPointProcess.tendsto_integral_expNeg_invSucc (μ := (P : Measure Omega)) hYMeas
  have hsNonneg : ∀ n, 0 ≤ PoissonPointProcess.invSuccScale n := by
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by
      positivity
    simpa [PoissonPointProcess.invSuccScale] using one_div_nonneg.mpr hn
  have hCoeffNonneg : ∀ n, 0 ≤ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n)) := by
    intro n
    have hExpLeOne : Real.exp (-(PoissonPointProcess.invSuccScale n)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      linarith [hsNonneg n]
    linarith
  have hScaledEq :
      ∀ n,
        ((1 - ENNReal.ofReal
            (PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n)))) *
          (kappa ∘ₘ mu) A) =
          ENNReal.ofReal
            ((1 - Real.exp (-(PoissonPointProcess.invSuccScale n))) *
              ((kappa ∘ₘ mu) A).toReal) := by
    intro n
    have hExpNonneg : 0 ≤ Real.exp (-(PoissonPointProcess.invSuccScale n)) := Real.exp_nonneg _
    have hCoeffEq :
        1 - ENNReal.ofReal (PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n))) =
          ENNReal.ofReal (1 - Real.exp (-(PoissonPointProcess.invSuccScale n))) := by
      have hExpEval :
          PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n)) =
            Real.exp (-(PoissonPointProcess.invSuccScale n)) := by
        rw [PoissonPointProcess.expNeg]
        simp [hsNonneg n]
      calc
        1 - ENNReal.ofReal (PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n)))
            = ENNReal.ofReal 1 - ENNReal.ofReal (Real.exp (-(PoissonPointProcess.invSuccScale n))) := by
                rw [hExpEval]
                simp
        _ = ENNReal.ofReal (1 - Real.exp (-(PoissonPointProcess.invSuccScale n))) := by
              simpa using (ENNReal.ofReal_sub 1 hExpNonneg).symm
    rw [hCoeffEq]
    rw [ENNReal.ofReal_mul (hCoeffNonneg n), ENNReal.ofReal_toReal hMuKappaFinite]
  have hRight :
      Filter.Tendsto
        (fun n : ℕ ↦
          PoissonPointProcess.expNeg
            (((1 - ENNReal.ofReal
                (PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n)))) *
              (kappa ∘ₘ mu) A)))
        Filter.atTop (nhds 1) := by
    have hs : Filter.Tendsto PoissonPointProcess.invSuccScale Filter.atTop (nhds 0) := by
      change Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hKernelLimit :
        Filter.Tendsto
          (fun n : ℕ ↦
            (1 - Real.exp (-(PoissonPointProcess.invSuccScale n))) *
              ((kappa ∘ₘ mu) A).toReal)
          Filter.atTop (nhds 0) := by
      have hCont :
          Continuous fun r : ℝ ↦
            (1 - Real.exp (-r)) * ((kappa ∘ₘ mu) A).toReal :=
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul continuous_const
      simpa [Function.comp_def] using hCont.continuousAt.tendsto.comp hs
    have hRewrite :
        (fun n : ℕ ↦
          PoissonPointProcess.expNeg
            (((1 - ENNReal.ofReal
                (PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n)))) *
              (kappa ∘ₘ mu) A))) =
          (fun n : ℕ ↦
            Real.exp
              (-((1 - Real.exp (-(PoissonPointProcess.invSuccScale n))) *
                ((kappa ∘ₘ mu) A).toReal))) := by
      funext n
      rw [hScaledEq n, PoissonPointProcess.expNeg]
      have hProdNonneg :
          0 ≤
            (1 - Real.exp (-(PoissonPointProcess.invSuccScale n))) *
              ((kappa ∘ₘ mu) A).toReal :=
        mul_nonneg (hCoeffNonneg n) ENNReal.toReal_nonneg
      simp [hProdNonneg]
    rw [hRewrite]
    have hContExp : Continuous (fun r : ℝ ↦ Real.exp (-r)) :=
      Real.continuous_exp.comp continuous_neg
    simpa [Function.comp_def] using hContExp.continuousAt.tendsto.comp hKernelLimit
  have hLaplaceScaled :
      ∀ n,
        ∫ ω, PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω)
          ∂(P : Measure Omega) =
          PoissonPointProcess.expNeg
            (((1 - ENNReal.ofReal
                (PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n)))) *
              (kappa ∘ₘ mu) A)) := by
    intro n
    simpa [Y] using
      kernelColoredRandomMeasure_apply_laplace
        P mu kappa Xi hXi hA (ENNReal.ofReal (PoissonPointProcess.invSuccScale n))
  have hLeftOne :
      Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω, PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω)
          ∂(P : Measure Omega))
        Filter.atTop (nhds 1) := by
    simpa [hLaplaceScaled] using hRight
  have hBOne : ((P : Measure Omega) B).toReal = 1 :=
    tendsto_nhds_unique hLeft hLeftOne
  have hBMeas : MeasurableSet B := measurableSet_lt hYMeas measurable_const
  have hBProbOne : (P : Measure Omega) B = 1 :=
    (ENNReal.toReal_eq_one_iff ((P : Measure Omega) B)).mp hBOne
  -- Proof comment: once the finiteness event has probability one, the projected mass is finite
  -- almost surely on the bounded measurable set `A`.
  change B ∈ ae (P : Measure Omega)
  exact (MeasureTheory.mem_ae_iff_prob_eq_one (μ := (P : Measure Omega)) hBMeas).2 hBProbOne

/-- If the kernel-composed intensity is finite on bounded measurable mark sets, the
mark projection is a boundedly finite random measure. -/
theorem kernelColoredRandomMeasure_isBoundedlyFiniteRandomMeasure
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) [hSigma : SigmaFinite mu]
    (kappa : Kernel E F) [IsMarkovKernel kappa]
    (Xi : Omega → Measure (E × F))
    (hXi : IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi)
    (hMuKappaFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        (kappa ∘ₘ mu) A ≠ ⊤) :
    IsBoundedlyFiniteRandomMeasure P (kernelColoredRandomMeasure Xi) := by
  refine ⟨measurable_kernelColoredRandomMeasure P Xi hXi.1, ?_⟩
  intro A hA hA_bdd
  -- Proof comment: the bounded-set Poisson Laplace identity already proves finiteness of every
  -- bounded measurable evaluation almost surely.
  exact kernelColoredRandomMeasure_apply_lt_top_ae
    P mu kappa Xi hXi hA hA_bdd (hMuKappaFinite hA hA_bdd)

/-- If the kernel-composed intensity is finite on bounded measurable mark sets, the
mark projection is a measurable, almost surely locally finite random measure. -/
theorem kernelColoredRandomMeasure_isRandomMeasure
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) [hSigma : SigmaFinite mu]
    (kappa : Kernel E F) [IsMarkovKernel kappa]
    (Xi : Omega → Measure (E × F))
    (hXi : IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi)
    (hMuKappaFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        (kappa ∘ₘ mu) A ≠ ⊤) :
    IsRandomMeasure P (kernelColoredRandomMeasure Xi) := by
  have hBF := kernelColoredRandomMeasure_isBoundedlyFiniteRandomMeasure
    P mu kappa Xi hXi hMuKappaFinite
  let K : CompactExhaustion F := CompactExhaustion.choice F
  exact ⟨hBF.measurable,
    ae_isLocallyFiniteMeasure_of_compactExhaustion (P := (P : Measure Omega)) K fun n ↦
      hBF.ae_lt_top_apply (K.isCompact n).measurableSet (K.isCompact n).isBounded⟩

/-- The compact-test Laplace functional of the mark projection is the Poisson formula
with a single integral against the kernel-composed intensity. -/
theorem kernelColoredRandomMeasure_compactLaplace
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) [IsMarkovKernel kappa]
    (X : Omega → Measure E) (hX : IsPoissonPointProcess mu P X)
    (Xi : Omega → Measure (E × F))
    (hXi : IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi)
    (hXiFst : (fun ω ↦ (Xi ω).fst) =ᵐ[(P : Measure Omega)] X)
    (hXkappa : IsRandomMeasure P (kernelColoredRandomMeasure Xi))
    (hMuKappaFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        (kappa ∘ₘ mu) A ≠ ⊤) :
    ∀ f : CompactlySupportedContinuousMap F NNReal,
      ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂kernelColoredRandomMeasure Xi ω) ∂(P : Measure Omega) =
        Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂(kappa ∘ₘ mu)) := by
  have hSigma : SigmaFinite mu :=
    @sigmaFinite_of_locallyFinite E _ mu _ _ hX.2.2.1
  have hMap : (mu ⊗ₘ kappa).map Prod.snd = kappa ∘ₘ mu := by
    rw [← Measure.snd, Measure.snd_compProd]
  have hImageLocal :
      ∀ᵐ ω ∂(P : Measure Omega), IsLocallyFiniteMeasure ((Xi ω).map Prod.snd) := by
    simpa only [kernelColoredRandomMeasure, Measure.snd] using hXkappa.2
  have hImageFinite ⦃A : Set F⦄ (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
      ((mu ⊗ₘ kappa).map Prod.snd) A ≠ ⊤ := by
    rw [hMap]
    exact hMuKappaFinite hA hAb
  intro f
  have hFormula :=
    PoissonPointProcess.compactLaplace_map P (mu ⊗ₘ kappa) Xi hXi Prod.snd measurable_snd
      hImageLocal hImageFinite f
  rw [hMap] at hFormula
  simpa only [kernelColoredRandomMeasure, Measure.snd] using hFormula

/-- A joint Poisson process witnesses a colored realization if it has the product-kernel
intensity, its first marginal is almost surely the original process, and its second
marginal is pointwise the colored process. -/
@[expose]
def IsKernelColoredRandomMeasureWitness
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) (X : Omega → Measure E)
    (Xi : Omega → Measure (E × F)) (Xkappa : Omega → Measure F) : Prop :=
  IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi ∧
    (fun ω ↦ (Xi ω).fst) =ᵐ[(P : Measure Omega)] X ∧
    Xkappa = kernelColoredRandomMeasure Xi

/-- The marked-process witness condition is equivalent to the joint Poisson law and
the first and second marginal equations. -/
theorem isKernelColoredRandomMeasureWitness_iff
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) (X : Omega → Measure E)
    (Xi : Omega → Measure (E × F)) (Xkappa : Omega → Measure F) :
    IsKernelColoredRandomMeasureWitness P mu kappa X Xi Xkappa ↔
      IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi ∧
        (fun ω ↦ (Xi ω).fst) =ᵐ[(P : Measure Omega)] X ∧
        Xkappa = kernelColoredRandomMeasure Xi := by
  rfl

/-- A colored realization is a specified measure-valued map admitting a joint Poisson
witness with the prescribed first and second marginals. -/
@[expose]
def IsKernelColoredRandomMeasure
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) (X : Omega → Measure E)
    (Xkappa : Omega → Measure F) : Prop :=
  ∃ Xi : Omega → Measure (E × F), IsKernelColoredRandomMeasureWitness P mu kappa X Xi Xkappa

/-- A specified measure-valued map is a colored realization exactly when it admits
a joint Poisson witness. -/
theorem isKernelColoredRandomMeasure_iff
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) (X : Omega → Measure E)
    (Xkappa : Omega → Measure F) :
    IsKernelColoredRandomMeasure P mu kappa X Xkappa ↔
      ∃ Xi : Omega → Measure (E × F),
        IsKernelColoredRandomMeasureWitness P mu kappa X Xi Xkappa := by
  rfl

/-- Choose a kernel-colored realization when one exists, and use the zero measure
at each sample otherwise. -/
@[expose]
noncomputable def kernelColoredRandomMeasureOf
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) (X : Omega → Measure E) :
    Omega → Measure F := by
  classical
  exact
    if hXkappa : ∃ Xkappa : Omega → Measure F, IsKernelColoredRandomMeasure P mu kappa X Xkappa then
      Classical.choose hXkappa
    else
      fun _ ↦ 0

/-- The selected map is a colored realization whenever one exists. -/
theorem kernelColoredRandomMeasureOf_spec
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) (X : Omega → Measure E)
    (hExists : ∃ Xkappa : Omega → Measure F, IsKernelColoredRandomMeasure P mu kappa X Xkappa) :
    IsKernelColoredRandomMeasure P mu kappa X (kernelColoredRandomMeasureOf P mu kappa X) := by
  classical
  unfold kernelColoredRandomMeasureOf
  simpa [hExists] using Classical.choose_spec hExists

/-- The mark projection of a joint Poisson witness is a random measure with the law
of any Poisson point process of the kernel-composed intensity, provided this
intensity is finite on bounded measurable mark sets. -/
theorem kernelColoredRandomMeasure_law_of_witness
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) [IsMarkovKernel kappa]
    (X : Omega → Measure E) (hX : IsPoissonPointProcess mu P X)
    (Xi : Omega → Measure (E × F))
    (hXi : IsPoissonPointProcess (mu ⊗ₘ kappa) P Xi)
    (hXiFst : (fun ω ↦ (Xi ω).fst) =ᵐ[(P : Measure Omega)] X)
    (hMuKappaFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        (kappa ∘ₘ mu) A ≠ ⊤) :
    ∃ hXkappaRandom : IsRandomMeasure P (kernelColoredRandomMeasure Xi),
      ∀ (P' : ProbabilityMeasure Omega') (Y : Omega' → Measure F)
        (hY : IsPoissonPointProcess (kappa ∘ₘ mu) P' Y),
          P.map hXkappaRandom.1.aemeasurable =
            poissonPointProcessLaw (kappa ∘ₘ mu) P' Y hY := by
  have hSigma : SigmaFinite mu :=
    @sigmaFinite_of_locallyFinite E _ mu _ _ hX.2.2.1
  let hXkappaRandom : IsRandomMeasure P (kernelColoredRandomMeasure Xi) :=
    kernelColoredRandomMeasure_isRandomMeasure P mu (hSigma := hSigma) kappa Xi hXi hMuKappaFinite
  refine ⟨hXkappaRandom, ?_⟩
  intro P' Y hY
  have hLaplace :
      ∀ f : CompactlySupportedContinuousMap F NNReal,
        ∫ ω, Real.exp (-∫ y, (f y : ℝ) ∂kernelColoredRandomMeasure Xi ω)
          ∂(P : Measure Omega) =
          Real.exp (∫ y, (Real.exp (-(f y : ℝ)) - 1) ∂(kappa ∘ₘ mu)) :=
    kernelColoredRandomMeasure_compactLaplace
      P mu kappa X hX Xi hXi hXiFst hXkappaRandom hMuKappaFinite
  let hXkappaBF : IsBoundedlyFiniteRandomMeasure P (kernelColoredRandomMeasure Xi) :=
    kernelColoredRandomMeasure_isBoundedlyFiniteRandomMeasure P mu (hSigma := hSigma) kappa Xi hXi hMuKappaFinite
  exact
    law_eq_poisson_of_compactLaplace
      P (kappa ∘ₘ mu) (kernelColoredRandomMeasure Xi) hXkappaRandom hXkappaBF
      hLaplace hMuKappaFinite P' Y hY

/-- A specified kernel-colored realization is a random measure with the law of every
Poisson point process of the kernel-composed intensity when this intensity is finite
on bounded measurable mark sets. -/
theorem kernelColoredRandomMeasure_law_eq_poisson
    [PseudoMetricSpace E] [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    [PseudoMetricSpace F] [BorelSpace F] [LocallyCompactSpace F] [PolishSpace F]
    (P : ProbabilityMeasure Omega) (mu : Measure E) (kappa : Kernel E F) [IsMarkovKernel kappa]
    (X : Omega → Measure E) (hX : IsPoissonPointProcess mu P X)
    (Xkappa : Omega → Measure F)
    (hXkappa : IsKernelColoredRandomMeasure P mu kappa X Xkappa)
    (hMuKappaFinite :
      ∀ ⦃A : Set F⦄, MeasurableSet A → Bornology.IsBounded A →
        (kappa ∘ₘ mu) A ≠ ⊤) :
    ∃ hXkappaRandom : IsRandomMeasure P Xkappa,
      ∀ (P' : ProbabilityMeasure Omega') (Y : Omega' → Measure F)
        (hY : IsPoissonPointProcess (kappa ∘ₘ mu) P' Y),
          P.map hXkappaRandom.1.aemeasurable =
            poissonPointProcessLaw (kappa ∘ₘ mu) P' Y hY := by
  rcases hXkappa with ⟨Xi, hXi, hXiFst, hEq⟩
  rw [hEq]
  have hExists :
      ∃ hXkappaRandom : IsRandomMeasure P (kernelColoredRandomMeasure Xi),
        ∀ (P' : ProbabilityMeasure Omega') (Y : Omega' → Measure F)
          (hY : IsPoissonPointProcess (kappa ∘ₘ mu) P' Y),
            P.map hXkappaRandom.1.aemeasurable =
              poissonPointProcessLaw (kappa ∘ₘ mu) P' Y hY :=
      kernelColoredRandomMeasure_law_of_witness
        P mu kappa X hX Xi hXi hXiFst hMuKappaFinite
  rcases hExists with
    ⟨hXkappaRandom, hLaw⟩
  exact ⟨hXkappaRandom, hLaw⟩

end ProbabilityTheory
