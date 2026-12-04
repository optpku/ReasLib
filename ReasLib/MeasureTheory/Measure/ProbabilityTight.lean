module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import ReasLib.MeasureTheory.Measure.Tight

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tightness on spaces of probability measures

On a Polish space `E`, every weakly compact family of probability measures is
tight. For a family of laws on `ProbabilityMeasure E`, tightness is equivalent to
a uniform bound on escape probabilities in the base space. For each `ε > 0`,
one compact set `K ⊆ E` works for the whole family: every law gives mass less
than `ε` to the probability measures assigning more than `ε` to `Kᶜ`.
-/

public section

open Set Filter

open scoped ENNReal NNReal

universe u

namespace MeasureTheory.ProbabilityMeasure

section

variable {E : Type u} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

/-- On a Polish space with its Borel measurable structure, a compact family of
probability measures is tight when viewed as a family of ordinary measures. -/
theorem isTightMeasureSet_of_isCompact {C : Set (ProbabilityMeasure E)} (hC : IsCompact C) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' C) := by
  -- Local instance justification (noncanonical choice): Prokhorov needs a complete metric inducing the given Polish topology.
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable E
  exact isTightMeasureSet_of_isCompact_closure hC.closure

/-- A compact family of probability measures on `E` admits one compact
set in `E` that uniformly bounds all escape masses. -/
private lemma exists_isCompact_uniform_escape_bound {C : Set (ProbabilityMeasure E)}
    (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ C, μ Kᶜ ≤ ENNReal.ofReal ε := by
  -- Use tightness of the measure image to extract a uniform bound.
  have htightC : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' C) :=
    isTightMeasureSet_of_isCompact (C := C) hC
  have hε' : 0 < ENNReal.ofReal ε := by
    simpa using ENNReal.ofReal_pos.mpr hε
  -- The standard tightness criterion returns the compact set controlling all measures in the view.
  obtain ⟨K, hK, hKbound⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htightC) (ENNReal.ofReal ε) hε'
  refine ⟨K, hK, ?_⟩
  intro μ hμ
  -- Apply the extracted estimate to the exact representative `(μ : Measure E)`.
  have hμview : ((μ : ProbabilityMeasure E) : Measure E) ∈ (ProbabilityMeasure.toMeasure '' C) := by
    exact ⟨μ, hμ, rfl⟩
  have hbound : ((μ : ProbabilityMeasure E) : Measure E) Kᶜ ≤ ENNReal.ofReal ε := by
    exact hKbound _ hμview
  simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hbound

/-- For a monotone sequence of compact sets and error bounds tending to zero, the
probability measures satisfying every complement-mass bound form a compact set. -/
private lemma isCompact_escape_class_of_monotone {u : ℕ → ℝ≥0} {K : ℕ → Set E}
    (hu : Tendsto u atTop (nhds 0)) (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K) :
    IsCompact {μ : ProbabilityMeasure E | ∀ n, μ (K n)ᶜ ≤ u n} := by
  -- The monotone alternative matches the Prokhorov compactness theorem directly.
  simpa using
    (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := u) (K := K)
      hu hK (Or.inr hmono))

section

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

/-- If `A n ⊆ K n` for every `n`, violating a complement-mass bound for some
`K n` implies violating the same bound for `A n`. -/
private lemma compl_escape_class_subset_iUnion {u : ℕ → ℝ≥0}
    {A K : ℕ → Set E} (hAK : ∀ n, A n ⊆ K n) :
    {μ : ProbabilityMeasure E | ∀ n, μ (K n)ᶜ ≤ u n}ᶜ ⊆
      ⋃ n, {μ : ProbabilityMeasure E | (u n : ℝ≥0∞) < μ (A n)ᶜ} := by
  intro μ hμ
  -- Failing one of the `K n` bounds forces the corresponding `A n` escape event.
  have hnot : ¬ ∀ n, μ (K n)ᶜ ≤ u n := by
    simpa using hμ
  rcases not_forall.mp hnot with ⟨n, hn⟩
  refine mem_iUnion.mpr ⟨n, ?_⟩
  have hltK : (u n : ℝ≥0∞) < μ (K n)ᶜ := by
    exact_mod_cast not_le.mp hn
  exact lt_of_lt_of_le hltK <| by
    exact_mod_cast ProbabilityMeasure.apply_mono μ (compl_subset_compl.mpr (hAK n))

/-- A set covered by countably many events has mass below `ε` if the sum of their
individual mass bounds is below `ε`. -/
private lemma measure_lt_of_tsum_escape_bounds
    (μbar : ProbabilityMeasure (ProbabilityMeasure E))
    {s : ℕ → Set (ProbabilityMeasure E)} {B : Set (ProbabilityMeasure E)}
    {u : ℕ → ℝ≥0} {ε : ℝ} (hB : B ⊆ ⋃ n, s n)
    (hs : ∀ n, μbar (s n) < (u n : ℝ≥0∞))
    (hu : ∑' n, (u n : ℝ≥0∞) < ENNReal.ofReal ε) :
    μbar B < ENNReal.ofReal ε := by
  -- After moving to the ambient measure, one application of countable subadditivity closes.
  have hmeasure : (μbar : Measure (ProbabilityMeasure E)) B < ENNReal.ofReal ε := by
    calc
      (μbar : Measure (ProbabilityMeasure E)) B
          ≤ (μbar : Measure (ProbabilityMeasure E)) (⋃ n, s n) := measure_mono hB
      _ ≤ ∑' n, (μbar : Measure (ProbabilityMeasure E)) (s n) := measure_iUnion_le _
      _ ≤ ∑' n, (u n : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using (hs n).le
      _ < ENNReal.ofReal ε := hu
  simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hmeasure

/-- Passing from `ProbabilityMeasure.toMeasure` to the corresponding
family of finite measures does not change the meta-tightness set. -/
private lemma toMeasure_image_eq_finiteMeasure_image
    (𝒦 : Set (ProbabilityMeasure (ProbabilityMeasure E))) :
    ProbabilityMeasure.toMeasure '' 𝒦 =
      FiniteMeasure.toMeasure '' (ProbabilityMeasure.toFiniteMeasure '' 𝒦) := by
  rw [Set.image_image]
  rfl

end

/-- The geometric sequence with ratio one half and the given scale tends to `0` in `ℝ≥0`. -/
private lemma tendsto_scaled_geometric_half (scale : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ scale * (1 / 2 : ℝ≥0) ^ n) atTop (nhds 0) := by
  -- Multiplication by the fixed scale preserves convergence to zero.
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n) atTop (nhds 0) := by
    exact NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  simpa using hpow.const_mul scale

/-- The `ℝ≥0∞` sum of the geometric sequence with ratio one half and the given scale is the
scale multiplied by `2`. -/
private lemma tsum_coe_scaled_geometric_half (scale : ℝ≥0) :
    ∑' n, ((scale * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) = (scale : ℝ≥0∞) * 2 := by
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, one_div, ENNReal.coe_inv_two,
    ENNReal.tsum_mul_left] using
    congrArg ((scale : ℝ≥0∞) * ·) ENNReal.tsum_geometric_two

/-- Tightness of the meta-family gives the compact small-escape
criterion in the base space `E`. -/
private lemma exists_isCompact_small_escape_of_tight
    (𝒦 : Set (ProbabilityMeasure (ProbabilityMeasure E)))
    (htight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' 𝒦)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ μbar ∈ 𝒦,
        μbar {μ : ProbabilityMeasure E | ENNReal.ofReal ε < μ Kᶜ} < ENNReal.ofReal ε := by
  rw [toMeasure_image_eq_finiteMeasure_image 𝒦] at htight
  intro ε hε
  -- First obtain a compact class of probability measures on `E` controlling the meta-family.
  obtain ⟨C, hC, hCsmall⟩ :=
    (FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt
      (ProbabilityMeasure.toFiniteMeasure '' 𝒦)).1 htight (ε / 2) (by positivity)
  -- Then tighten that compact class in `ProbabilityMeasure E` down to one compact set in `E`.
  obtain ⟨K, hK, hKbound⟩ :=
    exists_isCompact_uniform_escape_bound (C := C) hC hε
  refine ⟨K, hK, ?_⟩
  intro μbar hμbar
  have h_escape_subset : {μ : ProbabilityMeasure E | ENNReal.ofReal ε < μ Kᶜ} ⊆ Cᶜ := by
    intro μ hμ hμC
    exact (not_lt_of_ge (hKbound μ hμC)) hμ
  have hCsmall' : (μbar : Measure (ProbabilityMeasure E)) Cᶜ < ENNReal.ofReal (ε / 2) := by
    simpa using hCsmall μbar.toFiniteMeasure ⟨μbar, hμbar, rfl⟩
  have hhalf_lt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε := by
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by nlinarith)
  -- The bad escape event is contained in the complement of the compact class `C`.
  have hmeasure :
      (μbar : Measure (ProbabilityMeasure E))
        {μ : ProbabilityMeasure E | ENNReal.ofReal ε < μ Kᶜ} < ENNReal.ofReal ε := by
    calc
      (μbar : Measure (ProbabilityMeasure E))
          {μ : ProbabilityMeasure E | ENNReal.ofReal ε < μ Kᶜ}
          ≤ (μbar : Measure (ProbabilityMeasure E)) Cᶜ := measure_mono h_escape_subset
      _ < ENNReal.ofReal (ε / 2) := hCsmall'
      _ < ENNReal.ofReal ε := hhalf_lt
  simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hmeasure

/-- The compact small-escape criterion on `E` implies tightness of the
meta-family on `ProbabilityMeasure E`. -/
private lemma isTightMeasureSet_of_small_escape
    (𝒦 : Set (ProbabilityMeasure (ProbabilityMeasure E)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ μbar ∈ 𝒦,
        μbar {μ : ProbabilityMeasure E | ENNReal.ofReal ε < μ Kᶜ} < ENNReal.ofReal ε) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' 𝒦) := by
  rw [toMeasure_image_eq_finiteMeasure_image 𝒦]
  refine
    (FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt
      (ProbabilityMeasure.toFiniteMeasure '' 𝒦)).2 ?_
  intro ε hε
  let εHalf : ℝ≥0 := ⟨ε / 2, by positivity⟩
  let εQuarter : ℝ≥0 := εHalf / 2
  let u : ℕ → ℝ≥0 := fun n ↦ εQuarter * (1 / 2 : ℝ≥0) ^ n
  have hεHalf_pos : 0 < εHalf := by
    exact_mod_cast (show 0 < ε / 2 by nlinarith)
  have hεQuarter_pos : 0 < εQuarter := by
    dsimp [εQuarter]
    exact div_pos hεHalf_pos (by norm_num)
  have hu_pos_nnreal (n : ℕ) : 0 < u n := by
    dsimp [u]
    exact mul_pos hεQuarter_pos (pow_pos (by norm_num) n)
  have hu_pos (n : ℕ) : 0 < (u n : ℝ) := by
    exact_mod_cast hu_pos_nnreal n
  have hu_tendsto : Tendsto u atTop (nhds 0) := by
    simpa [u] using tendsto_scaled_geometric_half εQuarter
  have hAexists (n : ℕ) :
      ∃ A : Set E, IsCompact A ∧
        ∀ μbar ∈ 𝒦,
          μbar {μ : ProbabilityMeasure E | (u n : ℝ≥0∞) < μ Aᶜ} < (u n : ℝ≥0∞) := by
    obtain ⟨A, hA, hAescape⟩ := hsmall (u n : ℝ) (hu_pos n)
    refine ⟨A, hA, ?_⟩
    intro μbar hμbar
    simpa [ENNReal.ofReal_coe_nnreal] using hAescape μbar hμbar
  choose A hAcompact hAescape using hAexists
  let K : ℕ → Set E := fun n ↦ ⋃ i ∈ Set.Iic n, A i
  have hKcompact : ∀ n, IsCompact (K n) := by
    intro n
    -- Finite unions preserve compactness along the monotone exhaustion.
    simpa [K] using (finite_Iic n).isCompact_biUnion (fun i _ ↦ hAcompact i)
  have hKmono : Monotone K := by
    intro a b hab
    exact iUnion₂_mono' fun i hi ↦ ⟨i, hi.trans hab, Subset.rfl⟩
  let C : Set (ProbabilityMeasure E) := {μ : ProbabilityMeasure E | ∀ n, μ (K n)ᶜ ≤ u n}
  have hCcompact : IsCompact C := by
    -- Prokhorov compactness closes the class defined by the geometric escape controls.
    simpa [C] using
      isCompact_escape_class_of_monotone (u := u) (K := K) hu_tendsto hKcompact hKmono
  have hA_subset_K : ∀ n, A n ⊆ K n := by
    intro n x hx
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨by simp, hx⟩⟩
  have hCcompl_subset :
      Cᶜ ⊆ ⋃ n, {μ : ProbabilityMeasure E | (u n : ℝ≥0∞) < μ (A n)ᶜ} := by
    simpa [C] using
      compl_escape_class_subset_iUnion (u := u) (A := A) (K := K) hA_subset_K
  have hu_sum_lt : ∑' n, (u n : ℝ≥0∞) < ENNReal.ofReal ε := by
    calc
      ∑' n, (u n : ℝ≥0∞)
          = (εQuarter : ℝ≥0∞) * 2 := by
              simpa [u] using tsum_coe_scaled_geometric_half εQuarter
      _ = (εHalf : ℝ≥0∞) := by
        change ((((εHalf / 2 : ℝ≥0) * 2 : ℝ≥0)) : ℝ≥0∞) = (εHalf : ℝ≥0∞)
        norm_num
      _ = ENNReal.ofReal (ε / 2) := by
        change (εHalf : ℝ≥0∞) = ENNReal.ofReal (εHalf : ℝ)
        exact ENNReal.ofReal_coe_nnreal.symm
      _ < ENNReal.ofReal ε := by
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by nlinarith)
  refine ⟨C, hCcompact, ?_⟩
  intro ν hν
  rcases hν with ⟨μbar, hμbar, rfl⟩
  -- The complement of `C` sits inside a countable union of small escape events.
  simpa [C] using
    measure_lt_of_tsum_escape_bounds (μbar := μbar) hCcompl_subset
      (fun n ↦ hAescape n μbar hμbar) hu_sum_lt

/-- A family of probability measures on `ProbabilityMeasure E` is tight if and
only if, for every `ε > 0`, there is a compact set `K ⊆ E` such that every meta-measure in the
family gives mass `< ε` to the set of probability measures assigning mass `> ε` to `Kᶜ`. -/
theorem isTightMeasureSet_iff_exists_isCompact_small_escape
    (𝒦 : Set (ProbabilityMeasure (ProbabilityMeasure E))) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' 𝒦) ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        ∀ μbar ∈ 𝒦,
          μbar {μ : ProbabilityMeasure E | ENNReal.ofReal ε < μ Kᶜ} < ENNReal.ofReal ε := by
  constructor
  · exact exists_isCompact_small_escape_of_tight 𝒦
  · exact isTightMeasureSet_of_small_escape 𝒦

end

end MeasureTheory.ProbabilityMeasure
