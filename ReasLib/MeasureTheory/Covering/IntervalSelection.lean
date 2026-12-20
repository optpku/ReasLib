/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.Analysis.Real.NondegenerateInterval
public import ReasLib.MeasureTheory.Measure.Exhaustion

/-!
# Vitali selection for real intervals

Every nondegenerate interval covered by the definitions here is
Lebesgue measurable with measure equal to its length. Enlarging a
selected interval lets it cover intersecting intervals with controlled
lengths.

If a family of such intervals has a union of finite positive measure,
then for every `ε > 0` a finite pairwise disjoint subfamily has total
length greater than `(1 - ε) / 3` times the measure of the union.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Real.IsNondegenerateInterval

/-- Every nondegenerate interval is measurable. -/
lemma measurableSet {U : Set ℝ} (hU : IsNondegenerateInterval U) :
    MeasurableSet U := by
  -- unpack the witness and reduce to the standard measurable interval lemmas.
  rcases shape U hU with h | h | h | h <;> rw [h]
  · exact measurableSet_Icc
  · exact measurableSet_Ioc
  · exact measurableSet_Ico
  · exact measurableSet_Ioo

/-- The measure of a nondegenerate interval is its extracted length. -/
lemma volumeReal_eq_length {U : Set ℝ} (hU : IsNondegenerateInterval U) :
    volume.real U = length U hU := by
  -- all four bounded interval shapes have the same Lebesgue measure `b - a`.
  rcases shape U hU with h | h | h | h
  · calc
      volume.real U =
          volume.real (Set.Icc (leftEndpoint U hU) (rightEndpoint U hU)) := by
            exact congrArg volume.real h
      _ = rightEndpoint U hU - leftEndpoint U hU := by
        have hMeasure :
            volume.real (Set.Icc (leftEndpoint U hU) (rightEndpoint U hU)) =
              rightEndpoint U hU - leftEndpoint U hU :=
          Real.volume_real_Icc_of_le (leftEndpoint_lt_rightEndpoint U hU).le
        simpa using hMeasure
      _ = length U hU := by rfl
  · calc
      volume.real U =
          volume.real (Set.Ioc (leftEndpoint U hU) (rightEndpoint U hU)) := by
            exact congrArg volume.real h
      _ = rightEndpoint U hU - leftEndpoint U hU := by
        have hMeasure :
            volume.real (Set.Ioc (leftEndpoint U hU) (rightEndpoint U hU)) =
              rightEndpoint U hU - leftEndpoint U hU :=
          Real.volume_real_Ioc_of_le (leftEndpoint_lt_rightEndpoint U hU).le
        simpa using hMeasure
      _ = length U hU := by rfl
  · calc
      volume.real U =
          volume.real (Set.Ico (leftEndpoint U hU) (rightEndpoint U hU)) := by
            exact congrArg volume.real h
      _ = rightEndpoint U hU - leftEndpoint U hU := by
        have hMeasure :
            volume.real (Set.Ico (leftEndpoint U hU) (rightEndpoint U hU)) =
              rightEndpoint U hU - leftEndpoint U hU :=
          Real.volume_real_Ico_of_le (leftEndpoint_lt_rightEndpoint U hU).le
        simpa using hMeasure
      _ = length U hU := by rfl
  · calc
      volume.real U =
          volume.real (Set.Ioo (leftEndpoint U hU) (rightEndpoint U hU)) := by
            exact congrArg volume.real h
      _ = rightEndpoint U hU - leftEndpoint U hU := by
        have hMeasure :
            volume.real (Set.Ioo (leftEndpoint U hU) (rightEndpoint U hU)) =
              rightEndpoint U hU - leftEndpoint U hU :=
          Real.volume_real_Ioo_of_le (leftEndpoint_lt_rightEndpoint U hU).le
        simpa using hMeasure
      _ = length U hU := by rfl

/-- The `ρ`-expansion has the expected Lebesgue measure. -/
lemma volume_expansion {U : Set ℝ} (hU : IsNondegenerateInterval U)
    {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    volume (expansion U hU ρ) = ENNReal.ofReal ((1 + 2 * ρ) * volume.real U) := by
  -- the expansion is a closed interval whose new length is `(1 + 2ρ)` times the
  -- original length.
  rw [expansion, Real.volume_Icc]
  have hcalc :
      (rightEndpoint U hU + ρ * length U hU) -
          (leftEndpoint U hU - ρ * length U hU) =
        (1 + 2 * ρ) * length U hU := by
    unfold length
    ring
  rw [hcalc, volumeReal_eq_length hU]

/-- An interval intersecting `V` with no larger than `ρ` times the
measure of `V` is contained in the fixed `ρ`-expansion of `V`. -/
lemma subset_expansion_of_inter_of_volumeReal_le
    {U V : Set ℝ} (hU : IsNondegenerateInterval U) (hV : IsNondegenerateInterval V)
    {ρ : ℝ} (_hρ : 0 ≤ ρ) (hinter : (U ∩ V).Nonempty)
    (hvol : volume.real U ≤ ρ * volume.real V) :
    U ⊆ expansion V hV ρ := by
  -- choose one intersection point `z`; every point of `U` lies within one interval
  -- length of `z`, and that length is bounded by `ρ` times the length of `V`.
  rcases hinter with ⟨z, hzU, hzV⟩
  intro x hxU
  rw [expansion]
  obtain ⟨hzL, hzR⟩ := endpoint_bounds hV hzV
  have hxDist : |x - z| ≤ length U hU := abs_sub_le_length hU hxU hzU
  have hlen :
      length U hU ≤ ρ * length V hV := by
    simpa [volumeReal_eq_length hU, volumeReal_eq_length hV] using hvol
  obtain ⟨hxLower, hxUpper⟩ := abs_le.mp hxDist
  constructor <;> linarith

end Real.IsNondegenerateInterval

namespace MeasureTheory.Vitali

open Real (IsNondegenerateInterval)
open Real.IsNondegenerateInterval

/-- Vitali's abstract disjoint-subfamily theorem yields a countable
pairwise disjoint subfamily whose members control the sizes of all intervals in `𝓤`. -/
lemma exists_countable_disjoint_interval_selection
    (𝓤 : Set (Set ℝ)) (h𝓤 : ∀ U ∈ 𝓤, IsNondegenerateInterval U)
    (h𝓤_fin : volume (⋃₀ 𝓤) < ⊤) {τ : ℝ} (hτ : 1 < τ) :
    ∃ u ⊆ 𝓤,
      u.PairwiseDisjoint id ∧
      u.Countable ∧
      ∀ U ∈ 𝓤, ∃ V ∈ u, (U ∩ V).Nonempty ∧ volume.real U ≤ τ * volume.real V := by
  classical
  -- apply the abstract Vitali theorem with the interval itself as the body and
  -- `volume.real` as the size function, then package countability from nonempty interiors.
  obtain ⟨u, hu_subset, hu_disj, hu_cover⟩ :=
    _root_.Vitali.exists_disjoint_subfamily_covering_enlargement
      id 𝓤 (fun U ↦ volume.real U) τ hτ
      (fun U hU ↦ measureReal_nonneg)
      (volume.real (⋃₀ 𝓤))
      (fun U hU ↦ measureReal_mono (subset_sUnion_of_mem hU) h𝓤_fin.ne)
      (fun U hU ↦ nonempty (h𝓤 U hU))
  have hu_count : u.Countable := by
    -- disjoint intervals with nonempty interiors form a countable family in `ℝ`.
    exact hu_disj.countable_of_nonempty_interior fun U hU ↦
      interior_nonempty (h𝓤 U (hu_subset hU))
  exact ⟨u, hu_subset, hu_disj, hu_count, hu_cover⟩

/-- If every interval in `𝓤` is controlled by a selected interval in a
countable disjoint subfamily `u`, then the union of `𝓤` has measure at most `(1 + 2τ)` times the
measure of `⋃₀ u`. -/
lemma volumeReal_sUnion_le_of_interval_selection
    (𝓤 : Set (Set ℝ)) (h𝓤 : ∀ U ∈ 𝓤, IsNondegenerateInterval U)
    (h𝓤_fin : volume (⋃₀ 𝓤) < ⊤)
    {u : Set (Set ℝ)} (hu_subset : u ⊆ 𝓤) (hu_count : u.Countable)
    (hu_disj : u.PairwiseDisjoint id) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcover : ∀ U ∈ 𝓤, ∃ V ∈ u, (U ∩ V).Nonempty ∧ volume.real U ≤ τ * volume.real V) :
    volume.real (⋃₀ 𝓤) ≤ (1 + 2 * τ) * volume.real (⋃₀ u) := by
  classical
  have hu_union_fin : volume (⋃₀ u) < ⊤ := by
    exact lt_of_le_of_lt (measure_mono (sUnion_subset_sUnion hu_subset)) h𝓤_fin
  have hu_meas : ∀ U ∈ u, MeasurableSet U := by
    intro U hU
    exact measurableSet (h𝓤 U (hu_subset hU))
  have hu_mem_fin : ∀ U ∈ u, volume U ≠ ⊤ := by
    intro U hU
    exact ne_top_of_le_ne_top hu_union_fin.ne (measure_mono (subset_sUnion_of_mem hU))
  have hcover_subset :
      ⋃₀ 𝓤 ⊆ ⋃ V : u, expansion V.1 (h𝓤 V.1 (hu_subset V.2)) τ := by
    -- each `U ∈ 𝓤` is contained in the `τ`-expansion of a selected interval that
    -- intersects it and has comparable measure.
    intro x hx
    rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
    rcases hcover U hU with ⟨V, hV, hinter, hvol⟩
    refine mem_iUnion.2 ⟨⟨V, hV⟩, ?_⟩
    exact subset_expansion_of_inter_of_volumeReal_le
      (h𝓤 U hU) (h𝓤 V (hu_subset hV)) hτ hinter hvol hxU
  have hmeasure :
      volume (⋃₀ 𝓤) ≤ ENNReal.ofReal (1 + 2 * τ) * volume (⋃₀ u) := by
    have hfactor_nonneg : 0 ≤ 1 + 2 * τ := by
      linarith
    calc
      volume (⋃₀ 𝓤)
          ≤ volume (⋃ V : u, expansion V.1 (h𝓤 V.1 (hu_subset V.2)) τ) := by
            exact measure_mono hcover_subset
      _ ≤ ∑' V : u, volume (expansion V.1 (h𝓤 V.1 (hu_subset V.2)) τ) := by
            exact @measure_iUnion_le _ u _ _ _ volume hu_count.to_subtype _
      _ = ∑' V : u, ENNReal.ofReal ((1 + 2 * τ) * volume.real V.1) := by
            congr with V
            simpa using volume_expansion (h𝓤 V.1 (hu_subset V.2)) hτ
      _ = ∑' V : u, ENNReal.ofReal (1 + 2 * τ) * volume V.1 := by
            refine tsum_congr fun V ↦ ?_
            rw [ENNReal.ofReal_mul hfactor_nonneg,
              MeasureTheory.ofReal_measureReal (hu_mem_fin V.1 V.2)]
      _ = ENNReal.ofReal (1 + 2 * τ) * ∑' V : u, volume V.1 := by
            rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (1 + 2 * τ) * volume (⋃₀ u) := by
            rw [measure_sUnion hu_count hu_disj hu_meas]
  have hfactor_nonneg : 0 ≤ 1 + 2 * τ := by
    linarith
  have hscaled_fin :
      ENNReal.ofReal (1 + 2 * τ) * volume (⋃₀ u) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) hu_union_fin.ne
  -- after the ENNReal estimate is established, convert it back to real measure
  -- using finiteness of `⋃₀ u`.
  have hreal := ENNReal.toReal_mono hscaled_fin hmeasure
  calc
    volume.real (⋃₀ 𝓤) ≤ (ENNReal.ofReal (1 + 2 * τ) * volume (⋃₀ u)).toReal := hreal
    _ = (ENNReal.ofReal (1 + 2 * τ)).toReal * volume.real (⋃₀ u) := by
      rw [ENNReal.toReal_mul, Measure.real_def]
    _ = (1 + 2 * τ) * volume.real (⋃₀ u) := by
      rw [ENNReal.toReal_ofReal hfactor_nonneg]

/-- If `𝓤` is a family of genuine intervals in `ℝ` whose union has finite
positive Lebesgue measure, then for every `ε > 0` there is a finite pairwise disjoint subfamily
whose total measure is larger than `((1 - ε) / 3) * volume.real (⋃₀ 𝓤)`. -/
theorem exists_finset_interval_selection_one_third :
    ∀ 𝓤 : Set (Set ℝ), (∀ U ∈ 𝓤, IsNondegenerateInterval U) →
      0 < volume.real (⋃₀ 𝓤) → volume (⋃₀ 𝓤) < ⊤ →
      ∀ ε : ℝ, 0 < ε → ∃ s : Finset (Set ℝ),
        ((s : Set (Set ℝ)) ⊆ 𝓤 ∧ (s : Set (Set ℝ)).PairwiseDisjoint id) ∧
        ((1 - ε) / 3) * volume.real (⋃₀ 𝓤) < ∑ U ∈ s, volume.real U := by
  intro 𝓤 h𝓤 h𝓤_pos h𝓤_fin ε hε
  let τ : ℝ := 1 + ε / 4
  have hτ_gt : 1 < τ := by
    -- the Vitali selection parameter is chosen slightly above `1`.
    dsimp [τ]
    linarith
  have hτ_nonneg : 0 ≤ τ := by
    -- nonnegativity is the only hypothesis needed for the interval-expansion bound.
    dsimp [τ]
    linarith
  obtain ⟨u, hu_subset, hu_disj, hu_count, hu_cover⟩ :=
    exists_countable_disjoint_interval_selection 𝓤 h𝓤 h𝓤_fin hτ_gt
  have hu_fin : volume (⋃₀ u) < ⊤ := by
    exact lt_of_le_of_lt (measure_mono (sUnion_subset_sUnion hu_subset)) h𝓤_fin
  have hu_meas : ∀ U ∈ u, MeasurableSet U := by
    intro U hU
    exact measurableSet (h𝓤 U (hu_subset hU))
  have hscaled :
      volume.real (⋃₀ 𝓤) ≤ (1 + 2 * τ) * volume.real (⋃₀ u) := by
    -- the selected intervals cover `⋃₀ 𝓤` after fixed-size enlargement, so the
    -- total selected measure already carries a definite fraction of the whole union.
    exact volumeReal_sUnion_le_of_interval_selection 𝓤 h𝓤 h𝓤_fin hu_subset hu_count hu_disj hτ_nonneg
      hu_cover
  have hu_nonneg : 0 ≤ volume.real (⋃₀ u) := measureReal_nonneg
  have hfactor_lt_one : ((1 - ε) / 3 : ℝ) * (1 + 2 * τ) < 1 := by
    -- the special choice `τ = 1 + ε / 4` makes the resulting coefficient strictly
    -- smaller than `1`, which is the arithmetic heart of the `1/3` bound.
    dsimp [τ]
    nlinarith [hε]
  have htarget :
      ((1 - ε) / 3) * volume.real (⋃₀ 𝓤) < volume.real (⋃₀ u) := by
    by_cases hcoef_nonneg : 0 ≤ ((1 - ε) / 3 : ℝ)
    · have hscaled' :
          ((1 - ε) / 3 : ℝ) * volume.real (⋃₀ 𝓤) ≤
            (((1 - ε) / 3 : ℝ) * (1 + 2 * τ)) * volume.real (⋃₀ u) := by
        have := mul_le_mul_of_nonneg_left hscaled hcoef_nonneg
        simpa [mul_assoc] using this
      have hstrict :
          (((1 - ε) / 3 : ℝ) * (1 + 2 * τ)) * volume.real (⋃₀ u) <
            1 * volume.real (⋃₀ u) := by
        have hu_pos : 0 < volume.real (⋃₀ u) :=
          pos_of_mul_pos_right (h𝓤_pos.trans_le hscaled) (by linarith)
        exact mul_lt_mul_of_pos_right hfactor_lt_one hu_pos
      exact lt_of_le_of_lt hscaled' (by simpa using hstrict)
    · have hleft_neg : ((1 - ε) / 3 : ℝ) * volume.real (⋃₀ 𝓤) < 0 := by
        exact mul_neg_of_neg_of_pos (lt_of_not_ge hcoef_nonneg) h𝓤_pos
      exact lt_of_lt_of_le hleft_neg hu_nonneg
  obtain ⟨s, hs_subset, hs_disj, hs_sum⟩ :=
    Measure.exists_finset_lt_sum_of_lt_measureReal_sUnion volume hu_count hu_disj hu_meas hu_fin htarget
  exact ⟨s, ⟨hs_subset.trans hu_subset, hs_disj⟩, hs_sum⟩

end MeasureTheory.Vitali
