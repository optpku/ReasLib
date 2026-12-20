/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Harmonic
public import ReasLib.Probability.Process.Markov.Coupling
public import ReasLib.Probability.Process.Markov.Matrix
public import Mathlib.Probability.Martingale.Basic
import ReasLib.Probability.Process.Markov.OneStep
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Harmonic functions of Markov chains

A bounded harmonic function is fixed by every power of the transition
kernel. Its process of values along the chain is a martingale, and bounded
subharmonic and superharmonic functions give submartingales and
supermartingales, respectively. A successful coupling forces every
bounded harmonic function to be constant by bounding the difference
between its values at two starting states by the vanishing disagreement
probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 17 and 18.
-/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]

/-- A bounded real-valued function harmonic for a Markov matrix kernel is fixed by integration
against each kernel power, including the zeroth power. -/
lemma harmonicIntegral_pow_eq
    {p : E → E → ℝ≥0∞} [hMarkov : IsMarkovKernel (discreteMatrixKernel p)]
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_harmonic : IsHarmonic (discreteMatrixKernel p) f) :
    ∀ n : ℕ, ∀ x : E, ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) = f x := by
  let κ : Kernel E E := discreteMatrixKernel p
  have hharmonic := ((isHarmonic_iff _ _).mp hf_harmonic).2
  obtain ⟨R₀, hR₀⟩ := Bornology.IsBounded.exists_norm_le (s := Set.range f) hf_bdd
  let R : ℝ := max R₀ 1
  have hRbound : ∀ z : E, |f z| ≤ R := by
    intro z
    exact (hR₀ (f z) ⟨z, rfl⟩).trans (le_max_left _ _)
  intro n
  induction n with
  | zero =>
      intro x
      -- At time `0`, the kernel power is `Kernel.id`, so the integral is evaluation at `x`.
      rw [pow_zero]
      change ∫ z, f z ∂(Kernel.id x) = f x
      simpa [Kernel.id_apply] using (integral_dirac f x)
  | succ n ih =>
      intro x
      have hint : Integrable f ((κ ^ (n + 1)) x) := by
        refine Integrable.of_bound
          ((Measurable.of_discrete : Measurable f).aestronglyMeasurable) R ?_
        exact ae_of_all _ fun z ↦ hRbound z
      have hpow : κ ^ (n + 1) = κ ∘ₖ (κ ^ n) := by
        simpa only [pow_one, Nat.one_add] using (Kernel.pow_add κ 1 n)
      have hintComp : Integrable f ((κ ∘ₖ (κ ^ n)) x) := by
        simpa only [hpow] using hint
      -- Rewrite the `n + 1` step average as one more kernel application, then use the
      -- one-step harmonicity identity pointwise.
      calc
        ∫ z, f z ∂((κ ^ (n + 1)) x)
          = ∫ z, f z ∂((κ ∘ₖ (κ ^ n)) x) := by
              rw [hpow]
        _ = ∫ y, ∫ z, f z ∂κ y ∂((κ ^ n) x) :=
              Kernel.integral_comp (η := κ) (κ := κ ^ n) (a := x) hintComp
        _ = ∫ y, f y ∂((κ ^ n) x) := by
              refine integral_congr_ae ?_
              exact ae_of_all _ fun y ↦ (hharmonic y).symm
        _ = f x := ih x

/-- Along a realization of the matrix-kernel powers, the expectation of a bounded harmonic
function at every time equals its value at the starting state. -/
lemma harmonicExpectation_eq_start_of_realization
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_harmonic : IsHarmonic (discreteMatrixKernel p) f) (x : E) :
    ∀ n : ℕ, (P x : Measure Ω)[fun ω ↦ f (X n ω)] = f x := by
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  intro n
  -- Rewrite the expectation through the `n`-step kernel row, then use harmonic invariance.
  calc
    (P x : Measure Ω)[fun ω ↦ f (X n ω)]
      = ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) := by
          simpa using
            (markovRealization_integral_comp_transition_eq
              (p := p) (P := P) (X := X) (g := f) x n)
    _ = f x := harmonicIntegral_pow_eq (p := p) (hMarkov := hMarkov) hf_bdd hf_harmonic n x

-- Proof sketch: choose a successful Markov coupling `Z` from `HasSuccessfulCoupling p`. For
-- each pair of starting states `x` and `y`, rewrite the expectations of `f ((Z n).1)` and
-- `f ((Z n).2)` through the realized `n`-step kernel rows and then use harmonicity to show that
-- both expectations stay fixed at `f x` and `f y`. The tail-disagreement hypothesis bounds the
-- time-`n` disagreement event, and boundedness forces `|f x - f y|` to vanish.
/-- If a discrete Markov chain admits a successful coupling, every bounded real-valued function
harmonic for its matrix kernel is constant. -/
theorem bounded_harmonicFunction_constant_of_hasSuccessfulCoupling
    {p : E → E → ℝ≥0∞}
    (hcoupling : HasSuccessfulCoupling.{u, v} p)
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_harmonic : IsHarmonic (discreteMatrixKernel p) f) :
    ∀ x y : E, f x = f y := by
  intro x y
  rcases hcoupling.exists_successfulCoupling with ⟨Ω, _, P, Z, hsuccess⟩
  obtain ⟨R₀, hR₀⟩ := Bornology.IsBounded.exists_norm_le (s := Set.range f) hf_bdd
  let R : ℝ := max R₀ 1
  have hRpos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  let μ : Measure Ω := (P (x, y) : Measure Ω)
  let X₁ : ℕ → Ω → E := fun n ω ↦ (Z n ω).1
  let X₂ : ℕ → Ω → E := fun n ω ↦ (Z n ω).2
  let disagreement : ℕ → Set Ω := fun n ↦ {ω | X₁ n ω ≠ X₂ n ω}
  have hbound : ∀ z : E, |f z| ≤ R := by
    intro z
    exact (hR₀ (f z) ⟨z, rfl⟩).trans (le_max_left _ _)
  have hreal₁ :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n)
        (fun x' ↦ P (x', y)) X₁ := by
    simpa [X₁] using hsuccess.fst_realization y
  have hreal₂ :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n)
        (fun y' ↦ P (x, y')) X₂ := by
    simpa [X₂] using hsuccess.snd_realization x
  have hexpect₁ : ∀ n, μ[fun ω ↦ f (X₁ n ω)] = f x := by
    exact harmonicExpectation_eq_start_of_realization
      (p := p) (P := fun x' ↦ P (x', y)) (X := X₁) (hReal := hreal₁)
      hf_bdd hf_harmonic x
  have hexpect₂ : ∀ n, μ[fun ω ↦ f (X₂ n ω)] = f y := by
    exact harmonicExpectation_eq_start_of_realization
      (p := p) (P := fun y' ↦ P (x, y')) (X := X₂) (hReal := hreal₂)
      hf_bdd hf_harmonic y
  have hprob :
      Tendsto (fun n ↦ μ (disagreement n)) atTop (nhds 0) := by
    simpa [μ, disagreement, X₁, X₂] using
      (successfulCoupling_disagreementProb_tendsto_zero
        (Ω := Ω) (p := p) (P := P) (Z := Z) hsuccess x y)
  have hprobReal :
      Tendsto (fun n ↦ μ.real (disagreement n)) atTop (nhds 0) := by
    simpa [Measure.real] using
      ((ENNReal.tendsto_toReal_zero_iff
        (fun n ↦ measure_ne_top μ (disagreement n))).2 hprob)
  have hscaled :
      Tendsto (fun n ↦ (2 * R) * μ.real (disagreement n)) atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul (2 * R) hprobReal
  have hineq :
      ∀ n, |f x - f y| ≤ (2 * R) * μ.real (disagreement n) := by
    intro n
    have hmeas₁ : Measurable (X₁ n) := hreal₁.measurable_process n
    have hmeas₂ : Measurable (X₂ n) := hreal₂.measurable_process n
    have hcoordInt₁ : Integrable (fun ω ↦ f (X₁ n ω)) μ := by
      refine Integrable.of_bound
        (((Measurable.of_discrete : Measurable f).comp hmeas₁).aestronglyMeasurable) R ?_
      exact ae_of_all _ fun ω ↦ hbound (X₁ n ω)
    have hcoordInt₂ : Integrable (fun ω ↦ f (X₂ n ω)) μ := by
      refine Integrable.of_bound
        (((Measurable.of_discrete : Measurable f).comp hmeas₂).aestronglyMeasurable) R ?_
      exact ae_of_all _ fun ω ↦ hbound (X₂ n ω)
    have hdiffInt :
        Integrable (fun ω ↦ f (X₁ n ω) - f (X₂ n ω)) μ :=
      hcoordInt₁.sub hcoordInt₂
    -- Rewrite the difference of initial values as the expectation of the coordinate difference,
    -- then bound that expectation by the disagreement probability estimate.
    calc
      |f x - f y|
          = |μ[fun ω ↦ f (X₁ n ω)] - μ[fun ω ↦ f (X₂ n ω)]| := by
              rw [hexpect₁ n, hexpect₂ n]
      _ = |μ[fun ω ↦ f (X₁ n ω) - f (X₂ n ω)]| := by
            rw [integral_sub hcoordInt₁ hcoordInt₂]
      _ ≤ μ[fun ω ↦ |f (X₁ n ω) - f (X₂ n ω)|] := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := μ) (fun ω ↦ f (X₁ n ω) - f (X₂ n ω))
      _ ≤ (2 * R) * μ.real (disagreement n) := by
            simpa [disagreement] using
              (integral_abs_coordDifference_le_twoMul_disagreementProb
                (μ := μ) (f := f) (X := X₁ n) (Y := X₂ n) hmeas₁ hmeas₂
                (le_of_lt hRpos) hbound hdiffInt)
  have habs_le_zero : |f x - f y| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hscaled hineq
  have habs_eq_zero : |f x - f y| = 0 :=
    le_antisymm habs_le_zero (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs_eq_zero)

/-- A real observable of bounded range sampled along a coordinatewise measurable process
on a discrete measurable state space is integrable under each starting probability law. -/
private lemma integrable_comp_process_of_boundedRange
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E} {f : E → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hf_bdd : Bornology.IsBounded (Set.range f)) (x : E) :
    ∀ n, Integrable (fun ω ↦ f (X n ω)) (P x : Measure Ω) := by
  intro n
  obtain ⟨R, hR⟩ := hf_bdd.exists_norm_le
  refine Integrable.of_bound
    ((Measurable.of_discrete.comp (hX_meas n)).aestronglyMeasurable) R ?_
  exact ae_of_all _ fun ω ↦ hR (f (X n ω)) ⟨X n ω, rfl⟩

section

variable {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]

/-- Sampling a real observable of a discrete state space gives a strongly adapted process
when the state coordinates are measurable. -/
private lemma stronglyAdapted_comp_discrete
    (hX_meas : ∀ n : ℕ, Measurable (X n)) (f : E → ℝ) :
    StronglyAdapted (processFiltration X) (fun n ω ↦ f (X n ω)) := by
  intro n
  have hXn : Measurable[processFiltration X n] (X n) := by
    rw [processFiltration_apply]
    exact measurable_iff_comap_le.2
      (le_inf (hX_meas n).comap_le (present_le_generatedFiltrationSpace X n))
  exact (Measurable.of_discrete.comp hXn).stronglyMeasurable

/-- On each natural history event, the current set integral of a harmonic observable
equals the successor set integral. -/
private lemma harmonicSetIntegralSuccEq
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_harmonic : IsHarmonic (discreteMatrixKernel p) f) (x : E)
    (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s) :
    ∫ ω in s, f (X n ω) ∂(P x : Measure Ω) =
      ∫ ω in s, f (X (n + 1) ω) ∂(P x : Measure Ω) := by
  have hint := integrable_comp_process_of_boundedRange (P := P) hReal.measurable_process hf_bdd x
  have hstep :
      ∫ ω in s, f (X (n + 1) ω) ∂(P x : Measure Ω) =
        ∫ ω in s, (∫ y, f y ∂discreteMatrixKernel p (X n ω)) ∂(P x : Measure Ω) := by
    simpa only [pow_one] using
      hReal.setIntegral_succ_eq_kernelIntegral x n hs Measurable.of_discrete (hint (n + 1))
  rw [hstep]
  have hrow := ((isHarmonic_iff _ _).mp hf_harmonic).2
  exact integral_congr_ae (ae_of_all _ fun ω ↦ hrow (X n ω))

/-- On each natural history event, the current set integral of a subharmonic observable
is bounded above by the successor set integral. -/
private lemma subharmonicSetIntegralLeSucc
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_subharmonic : IsSubharmonic (discreteMatrixKernel p) f) (x : E)
    (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s) :
    ∫ ω in s, f (X n ω) ∂(P x : Measure Ω) ≤
      ∫ ω in s, f (X (n + 1) ω) ∂(P x : Measure Ω) := by
  have hint := integrable_comp_process_of_boundedRange (P := P) hReal.measurable_process hf_bdd x
  have hstep :
      ∫ ω in s, f (X (n + 1) ω) ∂(P x : Measure Ω) =
        ∫ ω in s, (∫ y, f y ∂discreteMatrixKernel p (X n ω)) ∂(P x : Measure Ω) := by
    simpa only [pow_one] using
      hReal.setIntegral_succ_eq_kernelIntegral x n hs Measurable.of_discrete (hint (n + 1))
  rw [hstep]
  have hrow := ((isSubharmonic_iff _ _).mp hf_subharmonic).2
  let μ : Measure Ω := (P x : Measure Ω).restrict s
  let ν : Measure E := μ.map (X n)
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  have hsucc : Integrable f (μ.map (X (n + 1))) :=
    (integrable_map_measure (Measurable.of_discrete : Measurable f).aestronglyMeasurable
      (hReal.measurable_process (n + 1)).aemeasurable).2 (hint (n + 1)).restrict
  have hlaw : μ.map (X (n + 1)) = (discreteMatrixKernel p ∘ₖ Kernel.const Unit ν) () := by
    rw [← Measure.comp_eq_comp_const_apply]
    simpa only [pow_one] using hReal.restrictMap_succ_eq_kernelComp x n hs
  have hcomp : Integrable f ((discreteMatrixKernel p ∘ₖ Kernel.const Unit ν) ()) := hlaw ▸ hsucc
  have havg : Integrable (fun ω ↦ ∫ y, f y ∂discreteMatrixKernel p (X n ω)) μ :=
    hcomp.integral_comp.comp_measurable (hReal.measurable_process n)
  exact integral_mono (hint n).restrict havg fun ω ↦ hrow (X n ω)

/-- On each natural history event, the current set integral of a superharmonic observable
bounds the successor set integral from above. -/
private lemma superharmonicSetIntegralSuccLe
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_superharmonic : IsSuperharmonic (discreteMatrixKernel p) f) (x : E)
    (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s) :
    ∫ ω in s, f (X (n + 1) ω) ∂(P x : Measure Ω) ≤
      ∫ ω in s, f (X n ω) ∂(P x : Measure Ω) := by
  have hint := integrable_comp_process_of_boundedRange (P := P) hReal.measurable_process hf_bdd x
  have hstep :
      ∫ ω in s, f (X (n + 1) ω) ∂(P x : Measure Ω) =
        ∫ ω in s, (∫ y, f y ∂discreteMatrixKernel p (X n ω)) ∂(P x : Measure Ω) := by
    simpa only [pow_one] using
      hReal.setIntegral_succ_eq_kernelIntegral x n hs Measurable.of_discrete (hint (n + 1))
  rw [hstep]
  have hrow := ((isSuperharmonic_iff _ _).mp hf_superharmonic).2
  let μ : Measure Ω := (P x : Measure Ω).restrict s
  let ν : Measure E := μ.map (X n)
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  have hsucc : Integrable f (μ.map (X (n + 1))) :=
    (integrable_map_measure (Measurable.of_discrete : Measurable f).aestronglyMeasurable
      (hReal.measurable_process (n + 1)).aemeasurable).2 (hint (n + 1)).restrict
  have hlaw : μ.map (X (n + 1)) = (discreteMatrixKernel p ∘ₖ Kernel.const Unit ν) () := by
    rw [← Measure.comp_eq_comp_const_apply]
    simpa only [pow_one] using hReal.restrictMap_succ_eq_kernelComp x n hs
  have hcomp : Integrable f ((discreteMatrixKernel p ∘ₖ Kernel.const Unit ν) ()) := hlaw ▸ hsucc
  have havg : Integrable (fun ω ↦ ∫ y, f y ∂discreteMatrixKernel p (X n ω)) μ :=
    hcomp.integral_comp.comp_measurable (hReal.measurable_process n)
  exact integral_mono havg (hint n).restrict fun ω ↦ hrow (X n ω)

/-- Along a realization of the discrete matrix-kernel powers, a real observable of bounded
range that is harmonic for the matrix kernel gives a martingale in the natural
filtration under the law from each starting state. -/
theorem harmonicFunction_comp_martingale
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_harmonic : IsHarmonic (discreteMatrixKernel p) f) (x : E) :
    Martingale (fun n ω ↦ f (X n ω)) (processFiltration X) (P x : Measure Ω) := by
  refine martingale_of_setIntegral_eq_succ
    (stronglyAdapted_comp_discrete hReal.measurable_process f)
    (integrable_comp_process_of_boundedRange (P := P) hReal.measurable_process hf_bdd x) ?_
  intro n s hs
  exact harmonicSetIntegralSuccEq hf_bdd hf_harmonic x n hs

/-- Along a realization of the discrete matrix-kernel powers, a real observable of bounded
range that is subharmonic for the matrix kernel gives a submartingale in the natural
filtration under the law from each starting state. -/
theorem subharmonicFunction_comp_submartingale
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_subharmonic : IsSubharmonic (discreteMatrixKernel p) f) (x : E) :
    Submartingale (fun n ω ↦ f (X n ω)) (processFiltration X) (P x : Measure Ω) := by
  refine submartingale_of_setIntegral_le_succ
    (stronglyAdapted_comp_discrete hReal.measurable_process f)
    (integrable_comp_process_of_boundedRange (P := P) hReal.measurable_process hf_bdd x) ?_
  intro n s hs
  exact subharmonicSetIntegralLeSucc hf_bdd hf_subharmonic x n hs

/-- Along a realization of the discrete matrix-kernel powers, a real observable of bounded
range that is superharmonic for the matrix kernel gives a supermartingale in the natural
filtration under the law from each starting state. -/
theorem superharmonicFunction_comp_supermartingale
    {f : E → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_superharmonic : IsSuperharmonic (discreteMatrixKernel p) f) (x : E) :
    Supermartingale (fun n ω ↦ f (X n ω)) (processFiltration X) (P x : Measure Ω) := by
  refine supermartingale_of_setIntegral_succ_le
    (stronglyAdapted_comp_discrete hReal.measurable_process f)
    (integrable_comp_process_of_boundedRange (P := P) hReal.measurable_process hf_bdd x) ?_
  intro n s hs
  exact superharmonicSetIntegralSuccLe hf_bdd hf_superharmonic x n hs

end

end ProbabilityTheory
