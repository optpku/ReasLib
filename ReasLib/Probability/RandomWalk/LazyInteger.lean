/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Uniform
public import ReasLib.Probability.Process.Markov.Coalescent
public import ReasLib.Probability.Process.Markov.Absorption
public import ReasLib.Probability.Kernel.TranslationMatrix
public import ReasLib.Probability.Kernel.Period
public import Mathlib.Probability.Distributions.Uniform
import ReasLib.Probability.RandomWalk.IntegerRecurrence
import ReasLib.Probability.RandomWalk.Markov
import ReasLib.Probability.Process.Markov.Communication
import ReasLib.Probability.Process.Markov.Irreducibility
import ReasLib.Probability.Kernel.Singleton
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coalescent coupling of the lazy integer walk

The walk has increments `-1`, `0`, and `1` with equal probability. Its self-loop
makes the kernel aperiodic. The free difference of two independent walks has an
integrable, mean-zero step law and hits zero almost surely from every starting
displacement.

Under the coalescent coupling the two coordinates move independently until they
meet and then move together. Their difference follows the free difference walk
until hitting zero, so the coupling succeeds almost surely.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open Filter MeasureTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

noncomputable section

universe v

namespace ProbabilityTheory.LazyInteger

/-- The one-step increment law of the lazy nearest-neighbor walk on `ℤ`: jump by `-1`, `0`, or
`1` with probability `1 / 3` each. -/
@[expose] def stepPMF : PMF ℤ :=
  (PMF.uniformOnFintype (Fin 3)).bind fun i ↦ PMF.pure (((i : ℕ) : ℤ) - 1)

/-- The transition matrix of the lazy nearest-neighbor walk on `ℤ`, viewed as the singleton-mass
presentation of the translation kernel driven by `stepPMF`. -/
abbrev stepMatrix : ℤ → ℤ → ℝ≥0∞ :=
  Kernel.translateStepMatrix ⟨stepPMF.toMeasure, inferInstance⟩

/-- The lazy nearest-neighbor step law assigns mass `1 / 3` exactly to
the increments `-1`, `0`, and `1`. -/
theorem stepPMF_apply (z : ℤ) :
    stepPMF z =
      if |z| ≤ 1 then
        1 / 3
      else
        0 := by
  by_cases hz : |z| ≤ 1
  · -- Proof comment: inside the support, `z` can only be `-1`, `0`, or `1`, so the finite
    -- enumeration of the uniform law closes the calculation.
    have hzcases : z = -1 ∨ z = 0 ∨ z = 1 := by
      have hz' : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hz
      omega
    rcases hzcases with rfl | rfl | rfl
    · simp [stepPMF, PMF.bind_apply, PMF.uniformOnFintype_apply,
        Fin.sum_univ_three]
    · simp [stepPMF, PMF.bind_apply, PMF.uniformOnFintype_apply,
        Fin.sum_univ_three]
    · simp [stepPMF, PMF.bind_apply, PMF.uniformOnFintype_apply,
        Fin.sum_univ_three]
  · -- Proof comment: outside `{-1, 0, 1}`, every Dirac summand in the finite support misses `z`.
    have hzoff : ∀ i : Fin 3, z ≠ (((i : ℕ) : ℤ) - 1) := by
      intro i
      fin_cases i
      · intro h
        subst h
        exact hz (by norm_num)
      · intro h
        subst h
        exact hz (by norm_num)
      · intro h
        subst h
        exact hz (by norm_num)
    simp [stepPMF, PMF.bind_apply, PMF.uniformOnFintype_apply, hz, hzoff]

/-- The lazy nearest-neighbor step law has finite first moment and zero
drift. -/
theorem stepPMF_integrable_mean_zero :
    Integrable (fun z : ℤ ↦ (z : ℝ)) stepPMF.toMeasure ∧
      ∫ z, (z : ℝ) ∂stepPMF.toMeasure = 0 := by
  let μ : Measure ℤ := stepPMF.toMeasure
  let A : Set ℤ := {z | |z| ≤ 1}
  have hAcompl_zero : μ Aᶜ = 0 := by
    -- Proof comment: outside `{-1, 0, 1}` the explicit PMF formula already vanishes.
    rw [PMF.toMeasure_apply (p := stepPMF)
      (show MeasurableSet Aᶜ from MeasurableSet.of_discrete)]
    refine ENNReal.tsum_eq_zero.2 ?_
    intro z
    by_cases hz : |z| ≤ 1
    · simp [A, hz]
    · simp [A, hz, stepPMF_apply]
  have hA_ae : ∀ᵐ z ∂μ, z ∈ A := by
    filter_upwards [compl_mem_ae_iff.2 hAcompl_zero] with z hz
    simpa using hz
  let g : ℤ → ℝ := fun z ↦ if z ∈ A then (z : ℝ) else 0
  have hg_integrable : Integrable g μ := by
    -- Proof comment: truncating to the three-point support bounds the observable by `1`.
    refine (integrable_const (1 : ℝ)).mono'
      (Measurable.of_discrete.aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ A
        · have hz' : |z| ≤ 1 := hz
          have hzreal : |(z : ℝ)| ≤ 1 := by
            exact_mod_cast hz'
          simpa [g, hz, Real.norm_eq_abs] using hzreal
        · simp [g, hz]
  have hfg_ae : (fun z : ℤ ↦ (z : ℝ)) =ᵐ[μ] g := by
    filter_upwards [hA_ae] with z hz
    simp [g, hz]
  have h_integrable : Integrable (fun z : ℤ ↦ (z : ℝ)) μ :=
    hg_integrable.congr hfg_ae.symm
  refine ⟨h_integrable, ?_⟩
  -- Proof comment: the expectation is the three-point sum of the explicit masses, and the
  -- symmetric `±1` contributions cancel.
  rw [show ∫ z, (z : ℝ) ∂μ =
      ∑' z : ℤ, (stepPMF z).toReal * (z : ℝ) by
        simpa [μ, smul_eq_mul] using
          (PMF.integral_eq_tsum stepPMF
            (fun z : ℤ ↦ (z : ℝ)) h_integrable)]
  rw [tsum_eq_sum (s := ({(-1 : ℤ), 0, 1} : Finset ℤ))]
  · norm_num [stepPMF_apply]
  · intro z hz
    have hz' : ¬ |z| ≤ 1 := by
      intro habs
      have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by
        have hzabs : -1 ≤ z ∧ z ≤ 1 := abs_le.mp habs
        omega
      rcases hcases with rfl | rfl | rfl <;> exact hz (by simp)
    simp [stepPMF_apply, hz']

/-- Evaluating `stepMatrix` on a singleton
target recovers the usual lazy nearest-neighbor transition probabilities. -/
theorem stepMatrix_apply (x y : ℤ) :
    stepMatrix x y =
      if |x - y| ≤ 1 then
        1 / 3
      else
        0 := by
  -- Proof comment: rewrite the translated singleton back to the increment `y - x` and then use
  -- the explicit step-law formula.
  change Kernel.translate stepPMF.toMeasure x {y} = _
  rw [Kernel.translate_apply_singleton, stepPMF.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  simpa [abs_sub_comm] using stepPMF_apply (y - x)

/-- The lazy nearest-neighbor walk has strictly positive one-step
holding probability at every state. -/
theorem stepMatrix_selfLoop_pos (x : ℤ) :
    0 < (discreteMatrixKernel stepMatrix) x ({x} : Set ℤ) := by
  -- Proof comment: the singleton mass at the current state is the step mass of increment `0`.
  rw [discreteMatrixKernel_apply_singleton, stepMatrix_apply]
  norm_num

/-- The lazy nearest-neighbor walk on `ℤ` is aperiodic because every
state has a positive one-step return probability. -/
theorem stepMatrix_isAperiodic :
    IsAperiodic (discreteMatrixKernel stepMatrix) := by
  intro x
  have hmem :
      1 ∈
        positiveTransitionStepSet
          (discreteMatrixKernel stepMatrix) x x := by
      rw [mem_positiveTransitionStepSet_iff]
      simpa [pow_one] using stepMatrix_selfLoop_pos x
  exact Nat.dvd_one.mp
    (statePeriod_dvd_of_mem_positiveTransitionStepSet
      (discreteMatrixKernel stepMatrix) x hmem)

section

variable {Ω : Type v} [MeasurableSpace Ω]
variable {P : ℤ × ℤ → ProbabilityMeasure Ω} {Z : ℕ → Ω → ℤ × ℤ}
variable [IsMarkovProcessRealization
  (fun n : ℕ ↦
    discreteMatrixKernel (independentCoalescentMatrix stepMatrix) ^ n)
  P Z]

omit [MeasurableSpace Ω] in
/-- Two integer coordinates disagree exactly when their difference is
nonzero. -/
private theorem disagreementEvent_eq_differenceEvent
    (Z : ℕ → Ω → ℤ × ℤ) (n : ℕ) :
    {ω | (Z n ω).1 ≠ (Z n ω).2} = {ω | (Z n ω).1 - (Z n ω).2 ≠ 0} := by
  -- Proof comment: on `ℤ`, equality of the two coordinates is equivalent to vanishing of their
  -- difference.
  ext ω
  change (Z n ω).1 ≠ (Z n ω).2 ↔ (Z n ω).1 - (Z n ω).2 ≠ 0
  constructor
  · intro h hsub
    exact h (sub_eq_zero.mp hsub)
  · intro h hxy
    apply h
    exact sub_eq_zero.mpr hxy

/-- The free one-step difference law of two independent lazy
nearest-neighbor increments. -/
@[expose] def differenceStepPMF : PMF ℤ :=
  let μ : Measure (ℤ × ℤ) := stepPMF.toMeasure.prod stepPMF.toMeasure
  let sub : ℤ × ℤ → ℤ := fun s ↦ s.1 - s.2
  (μ.map sub).toPMF

/-- The free difference walk attached to the lazy nearest-neighbor step
law is the translation kernel driven by `differenceStepPMF`. -/
abbrev differenceStepMatrix : ℤ → ℤ → ℝ≥0∞ :=
  Kernel.translateStepMatrix ⟨differenceStepPMF.toMeasure, inferInstance⟩

/-- The free lazy difference step law has finite first moment and zero
drift. -/
lemma differenceStepPMF_integrable_mean_zero :
    Integrable (fun z : ℤ ↦ (z : ℝ)) differenceStepPMF.toMeasure ∧
      ∫ z, (z : ℝ) ∂differenceStepPMF.toMeasure = 0 := by
  let μ : Measure ℤ := stepPMF.toMeasure
  let ν : Measure (ℤ × ℤ) := μ.prod μ
  let A : Set ℤ := {z | |z| ≤ 1}
  let B : Set (ℤ × ℤ) := {s | |s.1| ≤ 1 ∧ |s.2| ≤ 1}
  let f : ℤ × ℤ → ℝ := fun s ↦ ((s.1 - s.2 : ℤ) : ℝ)
  have hAcompl_zero : μ Aᶜ = 0 := by
    -- Proof comment: each coordinate step law is supported on `{-1, 0, 1}`.
    rw [PMF.toMeasure_apply (p := stepPMF)
      (show MeasurableSet Aᶜ from MeasurableSet.of_discrete)]
    refine ENNReal.tsum_eq_zero.2 ?_
    intro z
    by_cases hz : |z| ≤ 1
    · simp [A, hz]
    · simp [A, hz, stepPMF_apply]
  have hBcompl_subset :
      Bᶜ ⊆ (Aᶜ ×ˢ (Set.univ : Set ℤ)) ∪ ((Set.univ : Set ℤ) ×ˢ Aᶜ) := by
    intro s hs
    by_cases hs₁ : |s.1| ≤ 1
    · right
      simp [A, B, hs₁] at hs ⊢
      exact hs
    · left
      simp [A, hs₁]
  have hBcompl_zero : ν Bᶜ = 0 := by
    have hfst_zero : ν (Aᶜ ×ˢ (Set.univ : Set ℤ)) = 0 := by
      rw [Measure.prod_prod, hAcompl_zero]
      simp [μ]
    have hsnd_zero : ν ((Set.univ : Set ℤ) ×ˢ Aᶜ) = 0 := by
      rw [Measure.prod_prod, hAcompl_zero]
      simp [μ]
    refine le_antisymm ?_ bot_le
    calc
      ν Bᶜ ≤ ν ((Aᶜ ×ˢ (Set.univ : Set ℤ)) ∪ ((Set.univ : Set ℤ) ×ˢ Aᶜ)) := by
            exact measure_mono hBcompl_subset
      _ ≤ ν (Aᶜ ×ˢ (Set.univ : Set ℤ)) + ν ((Set.univ : Set ℤ) ×ˢ Aᶜ) := by
            exact measure_union_le _ _
      _ = 0 := by rw [hfst_zero, hsnd_zero, zero_add]
  have hB_ae : ∀ᵐ s ∂ν, s ∈ B := by
    filter_upwards [compl_mem_ae_iff.2 hBcompl_zero] with s hs
    simpa using hs
  let g : ℤ × ℤ → ℝ := fun s ↦ if s ∈ B then f s else 0
  have hg_integrable : Integrable g ν := by
    -- Proof comment: on the nine-point support, the difference observable is bounded by `2`.
    refine (integrable_const (2 : ℝ)).mono'
      (Measurable.of_discrete.aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun s => by
        by_cases hs : s ∈ B
        · have hs₁ : |s.1| ≤ 1 := hs.1
          have hs₂ : |s.2| ≤ 1 := hs.2
          have hs₁' : |(s.1 : ℝ)| ≤ 1 := by
            exact_mod_cast hs₁
          have hs₂' : |(s.2 : ℝ)| ≤ 1 := by
            exact_mod_cast hs₂
          have hbound : |((s.1 : ℝ) - s.2)| ≤ 2 := by
            calc
              |((s.1 : ℝ) - s.2)| = |(s.1 : ℝ) + (-(s.2 : ℝ))| := by ring_nf
              _ ≤ |(s.1 : ℝ)| + |-(s.2 : ℝ)| := abs_add_le _ _
              _ = |(s.1 : ℝ)| + |(s.2 : ℝ)| := by simp
              _ ≤ 2 := by linarith
          simpa [g, f, hs, Real.norm_eq_abs] using hbound
        · simp [g, hs]
  have hfg_ae : f =ᵐ[ν] g := by
    filter_upwards [hB_ae] with s hs
    simp [g, hs]
  have hf_integrable : Integrable f ν :=
    hg_integrable.congr hfg_ae.symm
  have hmap :
      differenceStepPMF.toMeasure = Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2) ν := by
    simp [differenceStepPMF, μ, ν, Measure.toPMF_toMeasure]
  have h_map_integrable :
      Integrable (fun z : ℤ ↦ (z : ℝ))
        (Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2) ν) := by
    have hcomp_eq :
        ((fun z : ℤ ↦ (z : ℝ)) ∘ fun s : ℤ × ℤ ↦ s.1 - s.2) = f := by
      funext s
      simp [f, Function.comp]
    have hcomp_integrable :
        Integrable (((fun z : ℤ ↦ (z : ℝ)) ∘ fun s : ℤ × ℤ ↦ s.1 - s.2)) ν := by
      rw [hcomp_eq]
      exact hf_integrable
    exact
      (integrable_map_measure
        (Measurable.of_discrete.aestronglyMeasurable :
          AEStronglyMeasurable (fun z : ℤ ↦ (z : ℝ))
            (Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2) ν))
        (by fun_prop : AEMeasurable (fun s : ℤ × ℤ ↦ s.1 - s.2) ν)).2 hcomp_integrable
  refine ⟨by simpa [hmap] using h_map_integrable, ?_⟩
  have hswap_map : Measure.map Prod.swap ν = ν := by
    simpa [ν] using (Measure.prod_swap (μ := μ) (ν := μ))
  have hswap_neg : ∀ s : ℤ × ℤ, f s.swap = -f s := by
    intro s
    dsimp [f]
    have h : s.2 - s.1 = -(s.1 - s.2 : ℤ) := by
      omega
    exact_mod_cast h
  have hsymm :
      ∫ s, f s ∂ν = ∫ s, f s.swap ∂ν := by
    calc
      ∫ s, f s ∂ν = ∫ s, f s ∂Measure.map Prod.swap ν := by rw [hswap_map]
      _ = ∫ s, f (Prod.swap s) ∂ν := by
            rw [MeasureTheory.integral_map
              (by fun_prop : AEMeasurable Prod.swap ν)
              (Measurable.of_discrete.aestronglyMeasurable :
                AEStronglyMeasurable f (Measure.map Prod.swap ν))]
  have hzero_pair : ∫ s, f s ∂ν = 0 := by
    have hEq : ∫ s, f s ∂ν = -∫ s, f s ∂ν := by
      calc
        ∫ s, f s ∂ν = ∫ s, f s.swap ∂ν := hsymm
        _ = ∫ s, -f s ∂ν := by
              refine integral_congr_ae ?_
              exact Filter.Eventually.of_forall fun s ↦ hswap_neg s
        _ = -∫ s, f s ∂ν := by rw [integral_neg]
    linarith
  -- Proof comment: the mapped difference law inherits integrability from the bounded product
  -- support, and the mean vanishes because swapping the two coordinates negates the difference
  -- while preserving the symmetric product law.
  rw [hmap]
  calc
    ∫ z, (z : ℝ) ∂Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2) ν =
        ∫ s, ((s.1 - s.2 : ℤ) : ℝ) ∂ν := by
          rw [MeasureTheory.integral_map
            (by fun_prop : AEMeasurable (fun s : ℤ × ℤ ↦ s.1 - s.2) ν)
            (Measurable.of_discrete.aestronglyMeasurable :
              AEStronglyMeasurable (fun z : ℤ ↦ (z : ℝ))
                (Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2) ν))]
    _ = 0 := by simpa [f] using hzero_pair

/-- Subtracting the coordinates of the product row yields the free lazy
difference kernel at the current displacement. -/
private lemma productRow_map_sub
    (x y : ℤ) :
    Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2)
      ((discreteMatrixKernel stepMatrix x).prod
        (discreteMatrixKernel stepMatrix y)) =
      discreteMatrixKernel differenceStepMatrix (x - y) := by
  let μ : Measure ℤ := stepPMF.toMeasure
  have hx :
      discreteMatrixKernel stepMatrix x =
        Measure.map (fun z : ℤ ↦ x + z) μ := by
    -- Proof comment: the row at `x` is the translation of the common increment law.
    rw [Kernel.discreteMatrixKernel_translateStepMatrix
      (⟨stepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)]
    exact (Kernel.translate_apply μ x).trans (Measure.dirac_conv x μ)
  have hy :
      discreteMatrixKernel stepMatrix y =
        Measure.map (fun z : ℤ ↦ y + z) μ := by
    -- Proof comment: the same translation formula applies to the row at `y`.
    rw [Kernel.discreteMatrixKernel_translateStepMatrix
      (⟨stepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)]
    exact (Kernel.translate_apply μ y).trans (Measure.dirac_conv y μ)
  have hcomp₁ :
      (fun s : ℤ × ℤ ↦ s.1 - s.2) ∘
          Prod.map (fun z : ℤ ↦ x + z) (fun z : ℤ ↦ y + z) =
        fun s : ℤ × ℤ ↦ (x - y) + (s.1 - s.2) := by
    funext s
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hcomp₂ :
      (fun s : ℤ × ℤ ↦ (x - y) + (s.1 - s.2)) =
        (fun z : ℤ ↦ (x - y) + z) ∘ (fun s : ℤ × ℤ ↦ s.1 - s.2) := by
    rfl
  rw [hx, hy]
  calc
    Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2)
        ((Measure.map (fun z : ℤ ↦ x + z) μ).prod
          (Measure.map (fun z : ℤ ↦ y + z) μ)) =
      Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2)
        ((μ.prod μ).map
          (Prod.map (fun z : ℤ ↦ x + z) (fun z : ℤ ↦ y + z))) := by
            rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    _ =
        Measure.map (fun s : ℤ × ℤ ↦ (x - y) + (s.1 - s.2)) (μ.prod μ) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          simp [hcomp₁]
    _ =
        Measure.map (fun z : ℤ ↦ (x - y) + z)
          (Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2) (μ.prod μ)) := by
            rw [hcomp₂]
            rw [← Measure.map_map (μ := μ.prod μ) (f := fun s : ℤ × ℤ ↦ s.1 - s.2)
              (g := fun z : ℤ ↦ (x - y) + z) (by fun_prop) (by fun_prop)]
    _ =
        Measure.map (fun z : ℤ ↦ (x - y) + z)
          differenceStepPMF.toMeasure := by
            simp [differenceStepPMF, μ]
    _ = discreteMatrixKernel differenceStepMatrix (x - y) := by
          rw [Kernel.discreteMatrixKernel_translateStepMatrix
            (⟨differenceStepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)]
          exact ((Kernel.translate_apply differenceStepPMF.toMeasure (x - y)).trans
            (Measure.dirac_conv (x - y) differenceStepPMF.toMeasure)).symm

/-- Subtracting the coordinates of one coalescent step gives the
absorbed lazy difference kernel. -/
lemma coalescentRow_map_sub
    (x y : ℤ) :
    Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2)
      (discreteMatrixKernel
        (independentCoalescentMatrix stepMatrix) (x, y)) =
      discreteMatrixKernel
        (Absorption.stepMatrix 0 differenceStepMatrix) (x - y) := by
  by_cases hxy : x = y
  · subst hxy
    have hOff :
        discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
          (x, x) {s : ℤ × ℤ | s.1 ≠ s.2} = 0 := by
      rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
      apply ENNReal.tsum_eq_zero.mpr
      rintro ⟨z, w⟩
      by_cases hzw : z = w
      · exact Set.indicator_of_notMem (by simpa using hzw) _
      · rw [Set.indicator_of_mem (show (z, w) ∈ {s : ℤ × ℤ | s.1 ≠ s.2} from hzw),
          discreteMatrixKernel_apply_singleton, independentCoalescentMatrix_apply_diag_of_ne stepMatrix hzw]
    refine Measure.ext_of_singleton ?_
    intro w
    by_cases hw : w = 0
    · subst hw
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
      have hpreimage :
          (fun s : ℤ × ℤ ↦ s.1 - s.2) ⁻¹' ({0} : Set ℤ) =
            {s : ℤ × ℤ | s.1 = s.2} := by
        ext s
        simp [sub_eq_zero]
      rw [hpreimage]
      have hDiag :
          discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
            (x, x) {s : ℤ × ℤ | s.1 = s.2} = 1 := by
        have hstochastic :
            IsStochasticMatrix
              (independentCoalescentMatrix stepMatrix) := by
          exact
            independentCoalescentMatrix_isStochasticMatrix
              (p := stepMatrix)
              (Kernel.isStochasticMatrix_translateStepMatrix
                (⟨stepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ))
        have hcompl_zero :
            discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
              (x, x) ({s : ℤ × ℤ | s.1 = s.2}ᶜ) = 0 := by
          simpa [Set.compl_ofPred, not_not] using hOff
        calc
          discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
              (x, x) {s : ℤ × ℤ | s.1 = s.2}
              =
          discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
              (x, x) Set.univ := by
                exact measure_of_measure_compl_eq_zero (μ := discreteMatrixKernel
                  (independentCoalescentMatrix stepMatrix) (x, x))
                  hcompl_zero
          _ = 1 := by
                simpa [discreteMatrixKernel_univ] using hstochastic (x, x)
      calc
        discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
            (x, x) {s : ℤ × ℤ | s.1 = s.2}
            = 1 := hDiag
        _ = discreteMatrixKernel (Absorption.stepMatrix 0 differenceStepMatrix) 0
              ({0} : Set ℤ) := by
                rw [discreteMatrixKernel_apply_singleton, Absorption.stepMatrix_apply_at]
                simp
        _ = discreteMatrixKernel (Absorption.stepMatrix 0 differenceStepMatrix) (x - x)
              ({0} : Set ℤ) := by
                simp
    · have hsubset :
          (fun s : ℤ × ℤ ↦ s.1 - s.2) ⁻¹' ({w} : Set ℤ) ⊆
            {s : ℤ × ℤ | s.1 ≠ s.2} := by
        intro s hs
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs
        have hne : s.1 - s.2 ≠ 0 := by
          rwa [hs]
        exact fun hEq ↦ hne (sub_eq_zero.mpr hEq)
      have hright :
          discreteMatrixKernel (Absorption.stepMatrix 0 differenceStepMatrix) (x - x)
            ({w} : Set ℤ) = 0 := by
        simpa [sub_self, hw] using
          (show
            discreteMatrixKernel (Absorption.stepMatrix 0 differenceStepMatrix) 0
              ({w} : Set ℤ) = 0 by
                rw [discreteMatrixKernel_apply_singleton,
                  Absorption.stepMatrix_apply_at]
                simp [hw])
      have hleft :
          Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2)
              (discreteMatrixKernel
                (independentCoalescentMatrix stepMatrix) (x, x))
              ({w} : Set ℤ) = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2)
              (discreteMatrixKernel
                (independentCoalescentMatrix stepMatrix) (x, x))
              ({w} : Set ℤ)
              =
            discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
              (x, x) ((fun s : ℤ × ℤ ↦ s.1 - s.2) ⁻¹' ({w} : Set ℤ)) := by
                rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
          _ ≤ discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
                (x, x) {s : ℤ × ℤ | s.1 ≠ s.2} := by
                  exact measure_mono hsubset
          _ = 0 := hOff
      rw [hleft, hright]
  · -- Proof comment: off the diagonal, the coalescent row factorizes, and subtracting the two
    -- coordinates recovers the free lazy difference kernel, which matches the absorbed kernel
    -- away from zero.
    change Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2) (Coalescent.kernel stepMatrix (x, y)) = _
    rw [Coalescent.kernel_apply_of_ne
      (Kernel.isStochasticMatrix_translateStepMatrix ⟨stepPMF.toMeasure, inferInstance⟩) hxy,
      productRow_map_sub]
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hrow :
        discreteMatrixKernel (Absorption.stepMatrix 0 differenceStepMatrix) (x - y) =
          discreteMatrixKernel differenceStepMatrix (x - y) := by
      refine Measure.ext_of_singleton ?_
      intro w
      rw [discreteMatrixKernel_apply_singleton, discreteMatrixKernel_apply_singleton]
      rw [Absorption.stepMatrix_apply_of_ne 0 differenceStepMatrix hdiff]
    exact hrow.symm

/-- The free lazy difference step law gives positive mass to `-1`. -/
private lemma differenceStepMass_negOne_pos :
    0 < differenceStepPMF.toMeasure ({(-1 : ℤ)} : Set ℤ) := by
  let μ : Measure ℤ := stepPMF.toMeasure
  let νprod : Measure (ℤ × ℤ) := μ.prod μ
  let diff : ℤ × ℤ → ℤ := fun s ↦ s.1 - s.2
  have hpair_pos :
      0 < νprod ({(0, 1)} : Set (ℤ × ℤ)) := by
    change 0 < (μ.prod μ) ({(0, 1)} : Set (ℤ × ℤ))
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rw [PMF.toMeasure_apply (p := stepPMF) (measurableSet_singleton 0)]
    rw [PMF.toMeasure_apply (p := stepPMF) (measurableSet_singleton 1)]
    norm_num [stepPMF_apply]
  have hsubset :
      ({(0, 1)} : Set (ℤ × ℤ)) ⊆ diff ⁻¹' ({(-1 : ℤ)} : Set ℤ) := by
    intro s hs
    simp only [Set.mem_singleton_iff] at hs
    simp [diff, hs]
  have hmap_pos :
      0 < Measure.map diff νprod ({(-1 : ℤ)} : Set ℤ) := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (-1 : ℤ))]
    exact lt_of_lt_of_le hpair_pos (measure_mono hsubset)
  simpa [differenceStepPMF, μ, νprod, diff, Measure.toPMF_toMeasure] using hmap_pos

/-- The free lazy difference step law gives positive mass to `1`. -/
private lemma differenceStepMass_posOne_pos :
    0 < differenceStepPMF.toMeasure ({(1 : ℤ)} : Set ℤ) := by
  let μ : Measure ℤ := stepPMF.toMeasure
  let νprod : Measure (ℤ × ℤ) := μ.prod μ
  let diff : ℤ × ℤ → ℤ := fun s ↦ s.1 - s.2
  have hpair_pos :
      0 < νprod ({(1, 0)} : Set (ℤ × ℤ)) := by
    change 0 < (μ.prod μ) ({(1, 0)} : Set (ℤ × ℤ))
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rw [PMF.toMeasure_apply (p := stepPMF) (measurableSet_singleton 1)]
    rw [PMF.toMeasure_apply (p := stepPMF) (measurableSet_singleton 0)]
    norm_num [stepPMF_apply]
  have hsubset :
      ({(1, 0)} : Set (ℤ × ℤ)) ⊆ diff ⁻¹' ({(1 : ℤ)} : Set ℤ) := by
    intro s hs
    simp only [Set.mem_singleton_iff] at hs
    simp [diff, hs]
  have hmap_pos :
      0 < Measure.map diff νprod ({(1 : ℤ)} : Set ℤ) := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (1 : ℤ))]
    exact lt_of_lt_of_le hpair_pos (measure_mono hsubset)
  simpa [differenceStepPMF, μ, νprod, diff, Measure.toPMF_toMeasure] using hmap_pos

/-- Every free-difference row has positive mass to move one step left. -/
private lemma differenceKernel_stepLeft_pos (t : ℤ) :
    0 < discreteMatrixKernel differenceStepMatrix t ({t - 1} : Set ℤ) := by
  -- Proof comment: translate the common increment law and use the positive `-1` increment mass.
  rw [Kernel.discreteMatrixKernel_translateStepMatrix
    (⟨differenceStepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ),
    Kernel.translate_apply_singleton]
  have hdisp : t - 1 - t = -1 := by omega
  rw [hdisp]
  exact differenceStepMass_negOne_pos

/-- Every free-difference row has positive mass to move one step right. -/
private lemma differenceKernel_stepRight_pos (t : ℤ) :
    0 < discreteMatrixKernel differenceStepMatrix t ({t + 1} : Set ℤ) := by
  -- Proof comment: translate the common increment law and use the positive `1` increment mass.
  rw [Kernel.discreteMatrixKernel_translateStepMatrix
    (⟨differenceStepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ),
    Kernel.translate_apply_singleton]
  have hdisp : t + 1 - t = 1 := by omega
  rw [hdisp]
  exact differenceStepMass_posOne_pos

/-- Every positive displacement reaches `0` by repeated left moves with
positive probability under the free lazy difference kernel. -/
private lemma differenceKernel_reachesZeroFromNat :
    ∀ n : ℕ, 0 < (discreteMatrixKernel differenceStepMatrix ^ (n + 1)) (n + 1 : ℤ)
      ({0} : Set ℤ) := by
  let κ : Kernel ℤ ℤ := discreteMatrixKernel differenceStepMatrix
  intro n
  induction n with
  | zero =>
      simpa [κ, pow_one] using differenceKernel_stepLeft_pos 1
  | succ n ih =>
      have hprev : (n + 2 : ℤ) - 1 = (n + 1 : ℤ) := by
        omega
      have hleft_step :
          0 < κ (n + 2 : ℤ) ({((n + 2 : ℤ) - 1)} : Set ℤ) := by
        simpa [κ] using differenceKernel_stepLeft_pos (n + 2)
      have hleft :
          0 < κ (n + 2 : ℤ) ({(n + 1 : ℤ)} : Set ℤ) := by
        simpa [hprev] using hleft_step
      have htail :
          0 < (κ ^ (n + 1)) (n + 1 : ℤ) ({0} : Set ℤ) := by
        simpa [κ] using ih
      have hcomp :
          0 < (((κ ^ (n + 1)) ∘ₖ κ) (n + 2 : ℤ)) ({0} : Set ℤ) :=
        compSingletonMass_pos_of_posSingletonMass hleft htail
      have happ :
          (((κ ^ (n + 1)) ∘ₖ κ) (n + 2 : ℤ)) ({0} : Set ℤ) =
            (κ ^ (n + 2)) (n + 2 : ℤ) ({0} : Set ℤ) := by
        change (((κ ^ n * κ) * κ) (n + 2 : ℤ)) ({0} : Set ℤ) =
          (κ ^ (n + 2)) (n + 2 : ℤ) ({0} : Set ℤ)
        simpa [pow_succ] using
          congrArg (fun ξ : Kernel ℤ ℤ ↦ ξ (n + 2 : ℤ) ({0} : Set ℤ))
            (mul_assoc (κ ^ n) κ κ)
      have hgoal : 0 < (κ ^ (n + 2)) (n + 2 : ℤ) ({0} : Set ℤ) := by
        rw [← happ]
        exact hcomp
      have hpow : n + 2 = n + 1 + 1 := by omega
      have hx : (n + 2 : ℤ) = (n + 1 : ℤ) + 1 := by omega
      simpa [κ, hpow, hx] using hgoal

/-- Every negative displacement reaches `0` by repeated right moves with
positive probability under the free lazy difference kernel. -/
private lemma differenceKernel_reachesZeroFromNegNat :
    ∀ n : ℕ, 0 < (discreteMatrixKernel differenceStepMatrix ^ (n + 1))
      (-((n + 1 : ℕ) : ℤ)) ({0} : Set ℤ) := by
  let κ : Kernel ℤ ℤ := discreteMatrixKernel differenceStepMatrix
  intro n
  induction n with
  | zero =>
      simpa [κ, pow_one] using differenceKernel_stepRight_pos (-1)
  | succ n ih =>
      have hnext :
          (-((n + 2 : ℕ) : ℤ)) + 1 = -((n + 1 : ℕ) : ℤ) := by
        omega
      have hright_step :
          0 < κ (-((n + 2 : ℕ) : ℤ)) ({(-((n + 2 : ℕ) : ℤ) + 1)} : Set ℤ) := by
        simpa [κ] using differenceKernel_stepRight_pos (-((n + 2 : ℕ) : ℤ))
      have hright :
          0 < κ (-((n + 2 : ℕ) : ℤ)) ({(-((n + 1 : ℕ) : ℤ))} : Set ℤ) := by
        rw [hnext] at hright_step
        simpa using hright_step
      have htail :
          0 < (κ ^ (n + 1)) (-((n + 1 : ℕ) : ℤ)) ({0} : Set ℤ) := by
        simpa [κ] using ih
      have hcomp :
          0 < (((κ ^ (n + 1)) ∘ₖ κ) (-((n + 2 : ℕ) : ℤ))) ({0} : Set ℤ) :=
        compSingletonMass_pos_of_posSingletonMass hright htail
      have happ :
          (((κ ^ (n + 1)) ∘ₖ κ) (-((n + 2 : ℕ) : ℤ))) ({0} : Set ℤ) =
            (κ ^ (n + 2)) (-((n + 2 : ℕ) : ℤ)) ({0} : Set ℤ) := by
        change (((κ ^ n * κ) * κ) (-((n + 2 : ℕ) : ℤ))) ({0} : Set ℤ) =
          (κ ^ (n + 2)) (-((n + 2 : ℕ) : ℤ)) ({0} : Set ℤ)
        simpa [pow_succ] using
          congrArg (fun ξ : Kernel ℤ ℤ ↦ ξ (-((n + 2 : ℕ) : ℤ)) ({0} : Set ℤ))
            (mul_assoc (κ ^ n) κ κ)
      have hgoal :
          0 < (κ ^ (n + 2)) (-((n + 2 : ℕ) : ℤ)) ({0} : Set ℤ) := by
        rw [← happ]
        exact hcomp
      have hpow : n + 2 = n + 1 + 1 := by omega
      have hx : (-((n + 2 : ℕ) : ℤ)) = -1 + (-1 + -↑n) := by
        omega
      simpa [κ, hpow, hx] using hgoal

/-- Every realization of the free lazy difference walk hits `0` almost
surely from every start. -/
theorem differenceWalk_hitZero_prob_eq_one
    {Ωq : Type*} [MeasurableSpace Ωq]
    {Pq : ℤ → ProbabilityMeasure Ωq}
    {Xq : ℕ → Ωq → ℤ}
    [IsMarkovProcessRealization
      (fun n ↦ discreteMatrixKernel differenceStepMatrix ^ n) Pq Xq] :
    ∀ z : ℤ, everHitsProbability Pq Xq z 0 = 1 := by
  let ν : ProbabilityMeasure ℤ := ⟨differenceStepPMF.toMeasure, inferInstance⟩
  have hconv :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ Kernel.translate (ν : Measure ℤ) ^ n) Pq Xq := by
    simpa [ν, Kernel.discreteMatrixKernel_translateStepMatrix (⟨differenceStepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)] using
      (inferInstance :
        IsMarkovProcessRealization
          (fun n ↦ discreteMatrixKernel differenceStepMatrix ^ n) Pq Xq)
  have hν_moment := differenceStepPMF_integrable_mean_zero
  have hrec : IsRecurrentMarkovChain Pq Xq := by
    simpa [ν] using
      (@IntegerWalk.recurrent_iff_mean_zero _ _ ν Pq Xq hν_moment.1 hconv).2 hν_moment.2
  intro z
  by_cases hz0 : z = 0
  · subst hz0
    simpa [IsRecurrentState] using hrec 0
  · have hzrec : IsRecurrentState Pq Xq z := hrec z
    let hproc : IsStochasticProcess Xq := fun n ↦ (inferInstance :
      IsMarkovProcessRealization
        (fun n ↦ discreteMatrixKernel differenceStepMatrix ^ n) Pq Xq).measurable_process n
    have hhit_pos : 0 < everHitsProbability Pq Xq z 0 := by
      rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
      · have hz_nonneg : 0 ≤ -z := by omega
        let n : ℕ := Int.toNat (-z)
        have hn_eq : (n : ℤ) = -z := by
          simpa [n] using Int.toNat_of_nonneg hz_nonneg
        cases hn : n with
        | zero =>
            exfalso
            have hz_eq : z = 0 := by
              have hnegz : (-z : ℤ) = 0 := by
                simpa [n, hn] using hn_eq
              omega
            exact hz0 hz_eq
        | succ m =>
            have hz_eq : z = -((m + 1 : ℕ) : ℤ) := by
              have hnegz : ((m + 1 : ℕ) : ℤ) = -z := by
                simpa [n, hn] using hn_eq
              omega
            have hstep :
                0 < (discreteMatrixKernel differenceStepMatrix ^ (m + 1)) z
                  ({0} : Set ℤ) := by
              have hbase :
                  0 < (discreteMatrixKernel differenceStepMatrix ^ (m + 1))
                    (-((m + 1 : ℕ) : ℤ)) ({0} : Set ℤ) :=
                differenceKernel_reachesZeroFromNegNat m
              simpa [hz_eq] using hbase
            have hgreen : 0 < greenFunctionFrom Pq Xq 1 z 0 :=
              greenFunctionFrom_one_pos_of_posStepMass
                (κ := fun n : ℕ ↦ discreteMatrixKernel differenceStepMatrix ^ n)
                Pq Xq (Nat.succ_pos m) hstep
            exact
              (greenFunctionFrom_one_pos_iff_everHitsProbability_pos Pq Xq hproc z 0).1 hgreen
      · simp at hz0
      · have hz_nonneg : 0 ≤ z := le_of_lt hzpos
        let n : ℕ := Int.toNat z
        have hn_eq : (n : ℤ) = z := by
          simpa [n] using Int.toNat_of_nonneg hz_nonneg
        cases hn : n with
        | zero =>
            exfalso
            have hz_eq : z = 0 := by
              simpa [n, hn] using hn_eq.symm
            exact hz0 hz_eq
        | succ m =>
            have hz_eq : z = (m + 1 : ℤ) := by
              simpa [n, hn] using hn_eq.symm
            have hstep :
                0 < (discreteMatrixKernel differenceStepMatrix ^ (m + 1)) z
                  ({0} : Set ℤ) := by
              have hbase :
                  0 < (discreteMatrixKernel differenceStepMatrix ^ (m + 1))
                    (m + 1 : ℤ) ({0} : Set ℤ) :=
                differenceKernel_reachesZeroFromNat m
              simpa [hz_eq] using hbase
            have hgreen : 0 < greenFunctionFrom Pq Xq 1 z 0 :=
              greenFunctionFrom_one_pos_of_posStepMass
                (κ := fun n : ℕ ↦ discreteMatrixKernel differenceStepMatrix ^ n)
                Pq Xq (Nat.succ_pos m) hstep
            exact
              (greenFunctionFrom_one_pos_iff_everHitsProbability_pos Pq Xq hproc z 0).1 hgreen
    -- Proof comment: recurrence of the starting state upgrades any positive hit probability to an
    -- almost-sure hit probability.
    exact
      _root_.ProbabilityTheory.IsRecurrentState.hit_prob_eq_one
        (P := Pq) (X := Xq)
        (κ := fun n : ℕ ↦ discreteMatrixKernel differenceStepMatrix ^ n)
        hzrec hhit_pos

/-- Subtracting the coalescent `n`-step law yields the absorbed lazy
difference `n`-step law at displacement `a - b`. -/
lemma coalescentPow_map_sub
    (n : ℕ) (a b : ℤ) :
    Measure.map (fun s : ℤ × ℤ ↦ s.1 - s.2)
      ((discreteMatrixKernel
        (independentCoalescentMatrix stepMatrix) ^ n) (a, b)) =
      (discreteMatrixKernel
        (Absorption.stepMatrix 0 differenceStepMatrix) ^ n) (a - b) := by
  let κPair : Kernel (ℤ × ℤ) (ℤ × ℤ) :=
    discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
  let κAbs : Kernel ℤ ℤ :=
    discreteMatrixKernel (Absorption.stepMatrix 0 differenceStepMatrix)
  let diff : ℤ × ℤ → ℤ := fun s ↦ s.1 - s.2
  have hdiff_meas : Measurable diff := Measurable.of_discrete
  induction n with
  | zero =>
      refine Measure.ext_of_singleton ?_
      intro w
      rw [Measure.map_apply hdiff_meas (measurableSet_singleton w)]
      simp only [pow_zero]
      change Measure.dirac (a, b) (diff ⁻¹' ({w} : Set ℤ)) =
        Measure.dirac (a - b) ({w} : Set ℤ)
      by_cases h : a - b = w
      · simp [Measure.dirac_apply', diff, h]
      · simp [Measure.dirac_apply', diff, h]
  | succ n ih =>
      refine Measure.ext_of_singleton ?_
      intro w
      have hpreimage_meas :
          MeasurableSet (diff ⁻¹' ({w} : Set ℤ)) :=
        hdiff_meas (measurableSet_singleton w)
      calc
        Measure.map diff ((κPair ^ (n + 1)) (a, b)) ({w} : Set ℤ) =
            ((κPair ^ (n + 1)) (a, b)) (diff ⁻¹' ({w} : Set ℤ)) := by
              rw [Measure.map_apply hdiff_meas (measurableSet_singleton w)]
        _ =
            ∫⁻ s : ℤ × ℤ, (κPair s) (diff ⁻¹' ({w} : Set ℤ)) ∂((κPair ^ n) (a, b)) := by
              rw [Kernel.pow_succ_apply_eq_lintegral κPair n (a, b) hpreimage_meas]
        _ =
            ∫⁻ s : ℤ × ℤ, Measure.map diff (κPair s) ({w} : Set ℤ) ∂((κPair ^ n) (a, b)) := by
              refine lintegral_congr_ae <| Filter.Eventually.of_forall ?_
              intro s
              symm
              exact Measure.map_apply hdiff_meas (measurableSet_singleton w)
        _ =
            ∫⁻ s : ℤ × ℤ, κAbs (diff s) ({w} : Set ℤ) ∂((κPair ^ n) (a, b)) := by
              refine lintegral_congr_ae <| Filter.Eventually.of_forall ?_
              intro s
              rcases s with ⟨c, d⟩
              have hrow : Measure.map diff (κPair (c, d)) = κAbs (c - d) := by
                simpa [κPair, κAbs, diff] using
                  coalescentRow_map_sub c d
              exact congrArg (fun μ : Measure ℤ ↦ μ ({w} : Set ℤ)) hrow
        _ =
            ∫⁻ z : ℤ, κAbs z ({w} : Set ℤ) ∂Measure.map diff ((κPair ^ n) (a, b)) := by
              symm
              exact
                MeasureTheory.lintegral_map'
                  (μ := ((κPair ^ n) (a, b)))
                  (f := fun z : ℤ ↦ κAbs z ({w} : Set ℤ))
                  (g := diff)
                  (Kernel.measurable_coe κAbs (measurableSet_singleton w)).aemeasurable
                  hdiff_meas.aemeasurable
        _ =
            ∫⁻ z : ℤ, κAbs z ({w} : Set ℤ) ∂((κAbs ^ n) (a - b)) := by
              rw [ih]
        _ = (κAbs ^ (n + 1)) (a - b) ({w} : Set ℤ) := by
              rw [Kernel.pow_succ_apply_eq_lintegral κAbs n (a - b) (measurableSet_singleton w)]

/-- For every starting pair, the probability of any disagreement at or after time `n` tends
to zero in a realization of the lazy nearest-neighbor coalescent. -/
lemma tailDisagreement_tendsto_zero :
    ∀ x y : ℤ,
      Tendsto
        (fun n ↦
          (P (x, y) : Measure Ω) (⋃ m ≥ n, {ω | (Z m ω).1 ≠ (Z m ω).2}))
        atTop (nhds 0) := by
  -- Realize the free difference walk and use its almost-sure hit of zero to control the
  -- absorbed difference law. Subtraction transports the pair law to this absorbed law,
  -- whose nonzero mass bounds the disagreement tail.
  let hrealization :
      IsMarkovProcessRealization
        (fun n : ℕ ↦
          discreteMatrixKernel
            (independentCoalescentMatrix stepMatrix) ^ n)
        P Z := inferInstance
  let κPair : Kernel (ℤ × ℤ) (ℤ × ℤ) :=
    discreteMatrixKernel (independentCoalescentMatrix stepMatrix)
  let κq : Kernel ℤ ℤ := discreteMatrixKernel differenceStepMatrix
  let κAbs : Kernel ℤ ℤ :=
    discreteMatrixKernel (Absorption.stepMatrix 0 differenceStepMatrix)
  have hκq_stochastic : IsStochasticMatrix differenceStepMatrix :=
    Kernel.isStochasticMatrix_translateStepMatrix (⟨differenceStepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)
  have hκq : IsMarkovKernel κq :=
    discreteMatrixKernel_isMarkovKernel differenceStepMatrix hκq_stochastic
  have hκAbs_stochastic :
      IsStochasticMatrix (Absorption.stepMatrix 0 differenceStepMatrix) := by
    exact
      Absorption.stepMatrix_isStochastic 0 differenceStepMatrix hκq_stochastic
  have hκAbs : IsMarkovKernel κAbs :=
    discreteMatrixKernel_isMarkovKernel
      (Absorption.stepMatrix 0 differenceStepMatrix) hκAbs_stochastic
  obtain ⟨Ωi, hΩi, Qq, Zlift, hZ_meas, hZ_law, hZ_indep, hQ_prob⟩ :=
    @ProbabilityTheory.exists_iid (ULift.{0} ℕ) ℤ _ (κq 0) (hκq.isProbabilityMeasure 0)
  let Qprob : ProbabilityMeasure Ωi := ⟨Qq, hQ_prob⟩
  let Zq : ℕ → Ωi → ℤ := fun n ω ↦ Zlift ⟨n⟩ ω
  have hZq_meas : ∀ n : ℕ, Measurable (Zq n) := by
    intro n
    simpa [Zq] using hZ_meas ⟨n⟩
  have hZq_law : ∀ n : ℕ, HasLaw (Zq n) (κq 0) (Qprob : Measure Ωi) := by
    intro n
    simpa [Zq, Qprob] using hZ_law ⟨n⟩
  have hZq_indep : iIndepFun Zq (Qprob : Measure Ωi) := by
    simpa [Zq, Qprob] using
      hZ_indep.precomp (g := fun n : ℕ ↦ (⟨n⟩ : ULift.{0} ℕ)) (by
        intro i j hij
        simpa using congrArg ULift.down hij)
  have hqreal :
      IsMarkovProcessRealization (fun n : ℕ ↦ κq ^ n)
        (productStartRandomWalkMeasure Qprob) (productStartRandomWalk Zq) := by
    exact
      productStartRandomWalk_isMarkovProcessRealization
        differenceStepMatrix hκq_stochastic
        (Kernel.isTranslationInvariant_translateStepMatrix
          (⟨differenceStepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ))
        Qprob Zq hZq_meas hZq_indep <| by
          intro n
          simpa [κq] using hZq_law n
  intro x y
  let offZero : Set ℤ := {w : ℤ | w ≠ 0}
  let diff : ℤ × ℤ → ℤ := fun s ↦ s.1 - s.2
  have hdiff_meas : Measurable diff := Measurable.of_discrete
  have hHit :
      ∀ z : ℤ,
        everHitsProbability (productStartRandomWalkMeasure Qprob) (productStartRandomWalk Zq) z 0 = 1 :=
    @differenceWalk_hitZero_prob_eq_one _ _
      (productStartRandomWalkMeasure Qprob) (productStartRandomWalk Zq) hqreal
  have hcurrent_tendsto :
      Tendsto
        (fun n ↦ (P (x, y) : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2})
        atTop (nhds 0) := by
    have habsorbed_tendsto :
        Tendsto
          (fun n ↦ (κAbs ^ n) (x - y) offZero)
          atTop (nhds 0) := by
      simpa [κAbs, offZero] using
        @Absorption.offStateMass_tendsto_zero_of_hit_prob_eq_one ℤ _ _ _
          _ _ differenceStepMatrix (productStartRandomWalkMeasure Qprob)
          (productStartRandomWalk Zq) hqreal 0 hκAbs hHit (x - y)
    have hcurrent_fun :
        (fun n ↦ (P (x, y) : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2}) =
          (fun n ↦ (κAbs ^ n) (x - y) offZero) := by
      funext n
      have hdiff_process_meas : Measurable (fun ω ↦ (Z n ω).1 - (Z n ω).2) :=
        hdiff_meas.comp (hrealization.measurable_process n)
      rw [disagreementEvent_eq_differenceEvent (Z := Z) n]
      have hpreimage :
          {ω | (Z n ω).1 - (Z n ω).2 ≠ 0} =
            (fun ω ↦ (Z n ω).1 - (Z n ω).2) ⁻¹' offZero := by
        ext ω
        simp [offZero]
      rw [hpreimage, ← Measure.map_apply hdiff_process_meas
        (show MeasurableSet offZero from MeasurableSet.of_discrete)]
      have hmap :
          Measure.map (fun ω ↦ (Z n ω).1 - (Z n ω).2) (P (x, y) : Measure Ω) =
            Measure.map diff ((κPair ^ n) (x, y)) := by
        calc
          Measure.map (fun ω ↦ (Z n ω).1 - (Z n ω).2) (P (x, y) : Measure Ω) =
              Measure.map diff (Measure.map (Z n) (P (x, y) : Measure Ω)) := by
                symm
                exact Measure.map_map hdiff_meas (hrealization.measurable_process n)
          _ = Measure.map diff ((κPair ^ n) (x, y)) := by
                rw [hrealization.transition_eq (x, y) n]
      rw [hmap]
      simpa [κAbs, offZero] using
        congrArg (fun μ : Measure ℤ ↦ μ offZero)
          (coalescentPow_map_sub n x y)
    -- Proof comment: current disagreement is exactly the absorbed difference nonzero mass,
    -- which equals bounded zero-avoidance for the free recurrent difference walk.
    simpa [hcurrent_fun] using habsorbed_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ ↦ (0 : ℝ≥0∞)) tendsto_const_nhds hcurrent_tendsto ?_ ?_
  · intro n
    exact bot_le
  · exact Coalescent.tailDisagreement_le_currentDisagreement
      (p := stepMatrix) (P := P) (Z := Z)
      (Kernel.isStochasticMatrix_translateStepMatrix
        (⟨stepPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)) x y

/-- Every realization of the independent coalescent chain associated with the lazy
nearest-neighbor walk on `ℤ` is a successful Markov coupling for that walk. -/
theorem isSuccessfulCoalescentCoupling :
    IsSuccessfulMarkovCoupling stepMatrix P Z := by
  refine
    { toIsMarkovCoupling :=
        Coalescent.isMarkovCoupling (p := stepMatrix) (P := P) (Z := Z)
      tail_disagreement_tendsto_zero := ?_ }
  exact tailDisagreement_tendsto_zero
    (P := P) (Z := Z)

end

end ProbabilityTheory.LazyInteger
