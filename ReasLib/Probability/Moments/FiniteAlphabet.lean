/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.FiniteProbabilityMeasure
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.Positivity

/-!
# First moments on a finite alphabet

A vector realization of the alphabet sends a law to the weighted sum of the
vectors, with weights given by the singleton masses. This first-moment map
is continuous on the space of laws on a finite discrete alphabet, measurable,
and affine. The attainable moments of laws absolutely continuous with respect
to a reference law form the convex hull of the vectors at its positive-mass atoms.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23, for the
  finite-alphabet large-deviation application of the first-moment map.
-/

set_option backward.isDefEq.respectTransparency false

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

universe u v

namespace ProbabilityTheory

/-- The first-moment map on probability measures supported on a finite alphabet `α`, computed from
the coordinate realization `v : α → Fin d → ℝ`. -/
@[expose] def finiteAlphabetFirstMoment {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} [Fintype α] (v : α → Fin d → ℝ) (ν : ProbabilityMeasure α) : Fin d → ℝ :=
  fun i ↦ ∑ a, ((ν {a} : NNReal) : ℝ) * v a i

/-- The fiber of the first-moment map above the vector `x`. -/
@[expose] def finiteAlphabetMomentFiber {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} [Fintype α] (v : α → Fin d → ℝ) (x : Fin d → ℝ) :
    Set (ProbabilityMeasure α) :=
  {ν | finiteAlphabetFirstMoment v ν = x}

/-- The first-moment map is continuous on the finite-alphabet
probability-measure space. -/
theorem continuous_finiteAlphabetFirstMoment {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]
    {d : ℕ} [Fintype α] (v : α → Fin d → ℝ) :
    Continuous (finiteAlphabetFirstMoment v) := by
  -- each coordinate is a finite sum of continuous singleton-mass coordinates.
  refine continuous_pi fun i ↦ ?_
  have hCoord :
      Continuous fun ν : ProbabilityMeasure α ↦
        ∑ a, (ν : Measure α).real {a} * v a i := by
    refine continuous_finsetSum _ fun a _ ↦ ?_
    exact (ProbabilityMeasure.continuous_real_singleton a).mul continuous_const
  simpa only [finiteAlphabetFirstMoment, ProbabilityMeasure.measureReal_eq_coe_coeFn] using hCoord

/-- The first-moment map is measurable for the Giry measurable space on
`ProbabilityMeasure α`. -/
theorem measurable_finiteAlphabetFirstMoment {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (v : α → Fin d → ℝ) :
    Measurable (finiteAlphabetFirstMoment v) := by
  -- each coordinate is a finite sum of measurable singleton-mass evaluations.
  refine Measurable.of_eval fun i ↦ ?_
  have hMass (a : α) : Measurable (fun ν : ProbabilityMeasure α ↦ (ν : Measure α).real {a}) :=
    ((Measure.measurable_coe (measurableSet_singleton a)).ennreal_toReal).comp
      (measurable_subtype_coe : Measurable (fun ν : ProbabilityMeasure α ↦ (ν : Measure α)))
  simp only [finiteAlphabetFirstMoment, ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact Finset.measurable_fun_sum Finset.univ fun a _ ↦ (hMass a).mul measurable_const

/-- The effective support of `μ` is the convex hull of the vectors
attached to the atoms with positive `μ`-mass. -/
@[expose] def finiteAlphabetSupportHull {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range fun a : {a // (μ : Measure α) {a} ≠ 0} ↦ v a.1)

/-- The effective support hull is convex by construction. -/
theorem finiteAlphabetSupportHull_convex {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) :
    Convex ℝ (finiteAlphabetSupportHull μ v) := by
  simpa [finiteAlphabetSupportHull] using
    (convex_convexHull ℝ (Set.range fun a : {a // (μ : Measure α) {a} ≠ 0} ↦ v a.1))

/-- The effective support hull is closed because it is the convex hull of
the finite positive-support image. -/
theorem finiteAlphabetSupportHull_isClosed {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) :
    IsClosed (finiteAlphabetSupportHull μ v) := by
  have hFinite :
      (Set.range fun a : {a // (μ : Measure α) {a} ≠ 0} ↦ v a.1).Finite :=
    Set.finite_range _
  simpa [finiteAlphabetSupportHull] using hFinite.isClosed_convexHull (𝕜 := ℝ)

/-- A probability measure on a finite alphabet has at least one atom with
positive mass. -/
theorem finiteAlphabet_exists_positiveSingletonMass {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : ProbabilityMeasure α) :
    ∃ a : α, (μ : Measure α) {a} ≠ 0 := by
  by_contra hNone
  push Not at hNone
  let p := (μ : Measure α).toPMF
  have hZero : (∑' a : α, p a) = 0 := by
    simp [p, Measure.toPMF_apply, hNone]
  exact zero_ne_one (hZero.symm.trans (PMF.tsum_coe p))

/-- The singleton masses of a finite-alphabet probability measure sum to
`1` after coercion to `ℝ`. -/
theorem finiteAlphabet_sum_singletonMassReal {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : ProbabilityMeasure α) :
    ∑ a : α, (((μ {a} : NNReal) : ℝ)) = 1 := by
  have hMass :
      (∑ a : α, (μ : Measure α) {a}) = (1 : ENNReal) := by
    rw [show (∑ a : α, (μ : Measure α) {a}) = ∑' a : α, (μ : Measure α) {a} by
      exact (tsum_fintype (f := fun a : α ↦ (μ : Measure α) {a})).symm]
    simpa only [Measure.toPMF_apply] using (PMF.tsum_coe ((μ : Measure α).toPMF))
  -- on a finite alphabet, converting the total singleton mass from `ENNReal` to
  -- `ℝ` preserves the normalization `∑ μ {a} = 1`.
  have hMassReal := congrArg ENNReal.toReal hMass
  rw [ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at hMassReal
  change (∑ a : α, (μ : Measure α).real {a}) = 1 at hMassReal
  simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using hMassReal

/-- An absolutely continuous finite-alphabet law has first moment inside
the convex hull of the positive-`μ` support. -/
theorem finiteAlphabetFirstMoment_memSupportHull_of_absolutelyContinuous {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ ν : ProbabilityMeasure α) (v : α → Fin d → ℝ)
    (h_ac : (ν : Measure α) ≪ (μ : Measure α)) :
    finiteAlphabetFirstMoment v ν ∈ finiteAlphabetSupportHull μ v := by
  classical
  obtain ⟨a₀, ha₀⟩ := finiteAlphabet_exists_positiveSingletonMass μ
  let z : α → Fin d → ℝ :=
    fun a ↦ if hμa : (μ : Measure α) {a} = 0 then v a₀ else v a
  have hz :
      ∀ a : α, z a ∈ Set.range fun b : {a // (μ : Measure α) {a} ≠ 0} ↦ v b.1 := by
    intro a
    by_cases hμa : (μ : Measure α) {a} = 0
    · exact ⟨⟨a₀, ha₀⟩, by simp [z, hμa]⟩
    · exact ⟨⟨a, hμa⟩, by simp [z, hμa]⟩
  have hx :
      ∑ a : α, (((ν {a} : NNReal) : ℝ)) • z a = finiteAlphabetFirstMoment v ν := by
    ext i
    have hzEq :
        ∀ a : α,
          (((ν {a} : NNReal) : ℝ)) * z a i =
            (((ν {a} : NNReal) : ℝ)) * v a i := by
      intro a
      by_cases hμa : (μ : Measure α) {a} = 0
      · have hνa : (ν : Measure α) {a} = 0 := h_ac hμa
        simp [z, hμa, hνa]
      · simp [z, hμa]
    -- the weights on `μ`-null atoms vanish under absolute continuity, so the
    -- modified support-only barycenter still computes the original first moment.
    calc
      (∑ a : α, (((ν {a} : NNReal) : ℝ)) • z a) i
          = ∑ a : α, (((ν {a} : NNReal) : ℝ)) * z a i := by
              simp [Pi.smul_apply]
      _ = ∑ a : α, (((ν {a} : NNReal) : ℝ)) * v a i := by
            refine Finset.sum_congr rfl fun a _ ↦ hzEq a
      _ = finiteAlphabetFirstMoment v ν i := by
            simp [finiteAlphabetFirstMoment]
  -- express the first moment as a convex combination of points from the positive
  -- support image of `μ`.
  refine mem_convexHull_of_exists_fintype
    (w := fun a : α ↦ (((ν {a} : NNReal) : ℝ))) (z := z) ?_ ?_ hz hx
  · intro a
    positivity
  · simpa using finiteAlphabet_sum_singletonMassReal ν

/-- On a finite alphabet, nullity of every `μ`-null singleton already
forces absolute continuity with respect to `μ`. -/
private theorem absolutelyContinuous_of_forall_nullSingleton {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] {ν μ : Measure α}
    (hNull : ∀ a : α, μ ({a} : Set α) = 0 → ν ({a} : Set α) = 0) :
    ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  rw [MeasureTheory.measure_null_iff_singleton (Set.to_countable s)] at hs0 ⊢
  intro a ha
  exact hNull a (hs0 a ha)

/-- Each first-moment coordinate is the integral of the corresponding
coordinate function. -/
theorem finiteAlphabetFirstMoment_apply_eq_integral {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (v : α → Fin d → ℝ)
    (ν : ProbabilityMeasure α) (i : Fin d) :
    finiteAlphabetFirstMoment v ν i = ∫ a, v a i ∂(ν : Measure α) := by
  -- on a finite alphabet, the Bochner integral is the finite weighted singleton
  -- sum used in the definition of the first moment.
  rw [MeasureTheory.integral_fintype (μ := (ν : Measure α)) (f := fun a : α ↦ v a i)
    Integrable.of_finite]
  symm
  calc
    ∑ a, (ν : Measure α).real {a} * v a i = ∑ a, (((ν {a} : NNReal) : ℝ)) * v a i := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [ProbabilityMeasure.measureReal_eq_coe_coeFn (ν := ν) ({a} : Set α)]
    _ = finiteAlphabetFirstMoment v ν i := by
          simp [finiteAlphabetFirstMoment]

/-- Every point in the effective support hull has a first-moment witness
that is absolutely continuous with respect to `μ`. -/
theorem exists_mem_finiteAlphabetMomentFiber_of_mem_supportHull {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) {x : Fin d → ℝ} (hx : x ∈ finiteAlphabetSupportHull μ v) :
    ∃ ν : ProbabilityMeasure α, ν ∈ finiteAlphabetMomentFiber v x ∧
      (ν : Measure α) ≪ (μ : Measure α) := by
  classical
  rw [finiteAlphabetSupportHull, mem_convexHull_iff_exists_fintype] at hx
  rcases hx with ⟨ι, _, w, z, hw₀, hw₁, hz, hx⟩
  choose a ha using hz
  let νm : Measure α := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i).1
  have hWeightSum : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · simpa using congrArg ENNReal.ofReal hw₁
    · intro i _
      exact hw₀ i
  have hνmProb : IsProbabilityMeasure νm := by
    refine ⟨?_⟩
    calc
      νm Set.univ = ∑ i, ENNReal.ofReal (w i) := by
        simp [νm]
      _ = 1 := hWeightSum
  let ν : ProbabilityMeasure α := ⟨νm, hνmProb⟩
  have hAc : (ν : Measure α) ≪ (μ : Measure α) := by
    refine absolutelyContinuous_of_forall_nullSingleton ?_
    intro b hb
    have hbNe : ∀ i, (a i).1 ≠ b := by
      intro i hab
      exact (hab ▸ (a i).2) hb
    -- every atom used in the convex representation already lies in the positive
    -- support of `μ`, so no `μ`-null singleton can receive mass under `ν`.
    change νm ({b} : Set α) = 0
    simp [νm, hbNe]
  have hMoment : finiteAlphabetFirstMoment v ν = x := by
    ext j
    calc
      finiteAlphabetFirstMoment v ν j = ∫ b, v b j ∂(ν : Measure α) := by
        rw [finiteAlphabetFirstMoment_apply_eq_integral (v := v) (ν := ν) (i := j)]
      _ = ∑ i, w i * v (a i).1 j := by
        change
          ∫ b, v b j ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i).1) =
            ∑ i, w i * v (a i).1 j
        rw [MeasureTheory.integral_finsetSum_measure]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac]
          simp [smul_eq_mul, hw₀ i]
        · intro i _
          exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      _ = ∑ i, w i * z i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [ha i]
      _ = x j := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun y : Fin d → ℝ ↦ y j) hx
  exact ⟨ν, by simpa [finiteAlphabetMomentFiber] using hMoment, hAc⟩

/-- The finite-alphabet first-moment map is affine on convex
combinations of probability measures. -/
theorem finiteAlphabetFirstMoment_convexCombination {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (v : α → Fin d → ℝ) (ν₁ ν₂ : ProbabilityMeasure α) (p : Set.Icc (0 : ℝ) 1) :
    let νp : ProbabilityMeasure α :=
      ⟨unitInterval.toNNReal p • (ν₁ : Measure α) +
          unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α), inferInstance⟩
    finiteAlphabetFirstMoment v νp =
      (p : ℝ) • finiteAlphabetFirstMoment v ν₁ +
        (unitInterval.symm p : ℝ) • finiteAlphabetFirstMoment v ν₂ := by
  let νp : ProbabilityMeasure α :=
    ⟨unitInterval.toNNReal p • (ν₁ : Measure α) +
        unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α), inferInstance⟩
  ext i
  -- after rewriting each coordinate as an integral, the mixed witness is handled
  -- by linearity of the Bochner integral in the measure argument.
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [finiteAlphabetFirstMoment_apply_eq_integral (v := v) (ν := νp),
    finiteAlphabetFirstMoment_apply_eq_integral (v := v) (ν := ν₁),
    finiteAlphabetFirstMoment_apply_eq_integral (v := v) (ν := ν₂)]
  change
    ∫ a, v a i ∂(unitInterval.toNNReal p • (ν₁ : Measure α) +
      unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α)) =
      (p : ℝ) * ∫ a, v a i ∂(ν₁ : Measure α) +
        (unitInterval.symm p : ℝ) * ∫ a, v a i ∂(ν₂ : Measure α)
  have hIntegralSmul₁ :
      ∫ a, v a i ∂unitInterval.toNNReal p • (ν₁ : Measure α) =
        (unitInterval.toNNReal p).toReal • ∫ a, v a i ∂(ν₁ : Measure α) := by
    simpa using
      (MeasureTheory.integral_smul_measure
        (f := fun a : α ↦ v a i) (μ := (ν₁ : Measure α)) (c := unitInterval.toNNReal p))
  have hIntegralSmul₂ :
      ∫ a, v a i ∂unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α) =
        (unitInterval.toNNReal (unitInterval.symm p)).toReal *
          ∫ a, v a i ∂(ν₂ : Measure α) := by
    simpa using
      (MeasureTheory.integral_smul_measure
        (f := fun a : α ↦ v a i) (μ := (ν₂ : Measure α))
        (c := unitInterval.toNNReal (unitInterval.symm p)))
  rw [MeasureTheory.integral_add_measure]
  · calc
      ∫ a, v a i ∂unitInterval.toNNReal p • (ν₁ : Measure α) +
          ∫ a, v a i ∂unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α)
          = (unitInterval.toNNReal p).toReal • ∫ a, v a i ∂(ν₁ : Measure α) +
              (unitInterval.toNNReal (unitInterval.symm p)).toReal •
                ∫ a, v a i ∂(ν₂ : Measure α) := by
                  rw [hIntegralSmul₁, hIntegralSmul₂]
                  simp [smul_eq_mul]
      _ = (p : ℝ) * ∫ a, v a i ∂(ν₁ : Measure α) +
            (unitInterval.symm p : ℝ) * ∫ a, v a i ∂(ν₂ : Measure α) := by
              simp
  · exact (Integrable.of_finite).smul_measure ENNReal.coe_ne_top
  · exact (Integrable.of_finite).smul_measure ENNReal.coe_ne_top

/-- Mixing two fiber witnesses stays in the corresponding mixed
first-moment fiber. -/
theorem finiteAlphabetMixedWitness_memMomentFiber {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (v : α → Fin d → ℝ) (ν₁ ν₂ : ProbabilityMeasure α) (x y : Fin d → ℝ)
    (p : Set.Icc (0 : ℝ) 1)
    (hν₁x : ν₁ ∈ finiteAlphabetMomentFiber v x)
    (hν₂y : ν₂ ∈ finiteAlphabetMomentFiber v y) :
    let νp : ProbabilityMeasure α :=
      ⟨unitInterval.toNNReal p • (ν₁ : Measure α) +
          unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α), inferInstance⟩
    νp ∈ finiteAlphabetMomentFiber v ((p : ℝ) • x + (unitInterval.symm p : ℝ) • y) := by
  let νp : ProbabilityMeasure α :=
    ⟨unitInterval.toNNReal p • (ν₁ : Measure α) +
        unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α), inferInstance⟩
  have hMoment₁ : finiteAlphabetFirstMoment v ν₁ = x := by
    simpa [finiteAlphabetMomentFiber] using hν₁x
  have hMoment₂ : finiteAlphabetFirstMoment v ν₂ = y := by
    simpa [finiteAlphabetMomentFiber] using hν₂y
  -- rewrite the mixed witness moment by the affine bridge and substitute the two
  -- endpoint fiber equalities.
  have hMixedMoment :
      finiteAlphabetFirstMoment v νp =
        (p : ℝ) • x + (unitInterval.symm p : ℝ) • y := by
    calc
      finiteAlphabetFirstMoment v νp =
          (p : ℝ) • finiteAlphabetFirstMoment v ν₁ +
            (unitInterval.symm p : ℝ) • finiteAlphabetFirstMoment v ν₂ := by
              simpa [νp] using
                (finiteAlphabetFirstMoment_convexCombination
                  (v := v) (ν₁ := ν₁) (ν₂ := ν₂) (p := p))
      _ = (p : ℝ) • x + (unitInterval.symm p : ℝ) • y := by
            rw [hMoment₁, hMoment₂]
  simpa [finiteAlphabetMomentFiber] using hMixedMoment

end ProbabilityTheory
