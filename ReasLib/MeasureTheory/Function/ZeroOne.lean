/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Almost-sure constancy from zero–one sublevel probabilities

An extended real random variable is almost surely constant if every
closed sublevel event has probability zero or one. The constant is the
infimum of the thresholds at which the sublevel probability is one.
The module also gives the real-valued version of this criterion.
-/

public section

open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If every closed sublevel event of an `EReal` random variable has
probability `0` or `1`, then the random variable is almost surely constant. -/
theorem MeasureTheory.ae_eq_const_of_ereal_Iic (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → EReal}
    (hF_meas : Measurable F)
    (h_zero_one : ∀ x : EReal, μ (F ⁻¹' Set.Iic x) = 0 ∨ μ (F ⁻¹' Set.Iic x) = 1) :
    ∃ c : EReal, F =ᵐ[μ] fun _ ↦ c := by
  classical
  let S : Set EReal := {x | μ (F ⁻¹' Set.Iic x) = 1}
  let c : EReal := sInf S
  have h_lower_null : ∀ q : {q : ℚ // (((q : ℝ) : EReal) < c)},
      μ (F ⁻¹' Set.Iic (((q : ℝ) : EReal))) = 0 := by
    intro q
    -- Any rational threshold strictly below `c` cannot already have probability `1`.
    rcases h_zero_one (((q : ℝ) : EReal)) with hq | hq
    · exact hq
    · exfalso
      have hq_mem : (((q : ℝ) : EReal)) ∈ S := by
        simpa [S] using hq
      have hc_le : c ≤ (((q : ℝ) : EReal)) := sInf_le hq_mem
      exact (not_le_of_gt q.2) hc_le
  have h_upper_null : ∀ q : {q : ℚ // c < (((q : ℝ) : EReal))},
      μ {ω | (((q : ℝ) : EReal)) < F ω} = 0 := by
    intro q
    -- A rational threshold strictly above `c` must dominate some threshold of probability `1`.
    have h_not_lower : ¬ ∀ y ∈ S, (((q : ℝ) : EReal)) ≤ y := by
      intro hq_lower
      have hq_le_c : (((q : ℝ) : EReal)) ≤ c := le_sInf hq_lower
      exact (not_le_of_gt q.2) hq_le_c
    obtain ⟨y, hyS, hylt⟩ : ∃ y ∈ S, y < (((q : ℝ) : EReal)) := by
      by_contra h_no
      apply h_not_lower
      intro y hyS'
      by_contra hyq
      exact h_no ⟨y, hyS', lt_of_not_ge hyq⟩
    have hy_one : μ (F ⁻¹' Set.Iic y) = 1 := by
      simpa [S] using hyS
    have hqy_mono : μ (F ⁻¹' Set.Iic y) ≤ μ (F ⁻¹' Set.Iic (((q : ℝ) : EReal))) := by
      exact MeasureTheory.measure_mono (μ := μ) <| by
        intro ω hω
        exact le_trans hω hylt.le
    have hq_one : μ (F ⁻¹' Set.Iic (((q : ℝ) : EReal))) = 1 := by
      exact le_antisymm prob_le_one (hy_one ▸ hqy_mono)
    have h_meas_q : MeasurableSet (F ⁻¹' Set.Iic (((q : ℝ) : EReal))) := by
      exact hF_meas measurableSet_Iic
    have h_fin_q : μ (F ⁻¹' Set.Iic (((q : ℝ) : EReal))) ≠ ⊤ := by
      rw [hq_one]
      simp
    have h_compl := measure_compl h_meas_q h_fin_q
    have h_set : {ω | (((q : ℝ) : EReal)) < F ω} =
        (F ⁻¹' Set.Iic (((q : ℝ) : EReal)))ᶜ := by
      ext ω
      simp [Set.mem_Iic, not_le]
    rw [h_set]
    simpa [hq_one, IsProbabilityMeasure.measure_univ] using h_compl
  have h_lower_union : {ω | F ω < c} =
      ⋃ q : {q : ℚ // (((q : ℝ) : EReal) < c)}, F ⁻¹' Set.Iic (((q : ℝ) : EReal)) := by
    ext ω
    constructor
    · intro hω
      -- Approximate a strict lower deviation by a rational threshold below `c`.
      rcases EReal.lt_iff_exists_rat_btwn.1 hω with ⟨q, hq_left, hq_right⟩
      refine Set.mem_iUnion.2 ?_
      exact ⟨⟨q, hq_right⟩, hq_left.le⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨q, hqω⟩
      exact lt_of_le_of_lt hqω q.2
  have h_upper_union : {ω | c < F ω} =
      ⋃ q : {q : ℚ // c < (((q : ℝ) : EReal))}, {ω | (((q : ℝ) : EReal)) < F ω} := by
    ext ω
    constructor
    · intro hω
      -- Approximate a strict upper deviation by a rational threshold above `c`.
      rcases EReal.lt_iff_exists_rat_btwn.1 hω with ⟨q, hq_left, hq_right⟩
      refine Set.mem_iUnion.2 ?_
      exact ⟨⟨q, hq_left⟩, hq_right⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨q, hqω⟩
      exact lt_trans q.2 hqω
  have h_lower_ae : ∀ᵐ ω ∂μ, ¬ F ω < c := by
    -- The lower tail is a countable union of null rational-threshold events.
    rw [ae_iff]
    have h_lower_measure : μ {ω | F ω < c} = 0 := by
      rw [h_lower_union]
      exact measure_iUnion_null h_lower_null
    simpa using h_lower_measure
  have h_upper_ae : ∀ᵐ ω ∂μ, ¬ c < F ω := by
    -- The upper tail is handled by the symmetric rational approximation from above.
    rw [ae_iff]
    have h_upper_measure : μ {ω | c < F ω} = 0 := by
      rw [h_upper_union]
      exact measure_iUnion_null h_upper_null
    simpa using h_upper_measure
  refine ⟨c, ?_⟩
  -- Outside a null set, neither strict inequality can hold, so the values must agree.
  filter_upwards [h_lower_ae, h_upper_ae] with ω hω_lower hω_upper
  exact le_antisymm (le_of_not_gt hω_upper) (le_of_not_gt hω_lower)

/-- If every real closed sublevel set has probability `0` or `1`,
then the real-valued random variable is almost surely constant. -/
theorem MeasureTheory.ae_eq_const_of_real_Iic (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hF_meas : Measurable F)
    (h_zero_one : ∀ x : ℝ, μ (F ⁻¹' Set.Iic x) = 0 ∨ μ (F ⁻¹' Set.Iic x) = 1) :
    ∃ c : ℝ, F =ᵐ[μ] fun _ ↦ c := by
  let FE : Ω → EReal := fun ω ↦ (F ω : EReal)
  have hFE_meas : Measurable FE := by
    -- Coercing a measurable real map into `EReal` preserves measurability.
    simpa only [FE, Function.comp_def] using measurable_coe_real_ereal.comp hF_meas
  have hFE_zero_one : ∀ x : EReal, μ (FE ⁻¹' Set.Iic x) = 0 ∨ μ (FE ⁻¹' Set.Iic x) = 1 := by
    intro x
    -- The only new thresholds are `⊥` and `⊤`; the real thresholds are exactly the hypothesis.
    refine EReal.rec ?_ ?_ ?_ x
    · left
      rw [show Set.Iic (⊥ : EReal) = {⊥} by ext y; simp]
      have hempty : FE ⁻¹' ({⊥} : Set EReal) = ∅ := by
        ext ω
        simp [FE]
      simp [hempty]
    · intro a
      have hpre : FE ⁻¹' Set.Iic (a : EReal) = F ⁻¹' Set.Iic a := by
        ext ω
        simp [FE]
      simpa [hpre] using h_zero_one a
    · right
      simp [IsProbabilityMeasure.measure_univ]
  rcases MeasureTheory.ae_eq_const_of_ereal_Iic μ hFE_meas hFE_zero_one with ⟨cE, hcE⟩
  refine ⟨cE.toReal, ?_⟩
  -- Apply `EReal.toReal` to the almost-sure `EReal` equality to recover a real constant.
  filter_upwards [hcE] with ω hω
  simpa [FE] using congrArg EReal.toReal hω
