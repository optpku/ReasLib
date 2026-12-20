/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.AddContent.Restriction
import ReasLib.Data.ENNReal.Infimum
import ReasLib.MeasureTheory.OuterMeasure.Induced
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Completion of a measure extended from a semiring

A σ-subadditive content on a semiring induces an outer measure and a measure on
the generated σ-algebra. When the extended measure has finite spanning sets in
the semiring, every Carathéodory-measurable set lies between two sets in the
generated σ-algebra whose difference is null. The measurable bounds are
obtained by approximation on the finite spanning sets.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

universe u

variable {Ω : Type u}

/-- Data of a measurable sandwich for `A` by sets from `MeasurableSpace.generateFrom 𝒜`
with null `μ`-measure gap. -/
structure GenerateFromNullSandwich
    (𝒜 : Set (Set Ω)) (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (A : Set Ω) where
  lower : Set Ω
  upper : Set Ω
  lower_measurable : MeasurableSet[MeasurableSpace.generateFrom 𝒜] lower
  upper_measurable : MeasurableSet[MeasurableSpace.generateFrom 𝒜] upper
  lower_subset : lower ⊆ A
  upper_subset : A ⊆ upper
  measure_diff_eq_zero : μ (upper \ lower) = 0

-- Proof sketch: for the outer measure induced by the semiring content, approximate a
-- Carathéodory-measurable set from above and below by sets in `σ(𝒜)` with arbitrarily small
-- outer-measure error on finite spanning pieces, then pass to intersections and complements to
-- obtain a measurable sandwich differing by a null set.
/-- On a finite-measure measurable slice `E`, a Carathéodory-measurable
set `A` admits a `generateFrom 𝒜`-measurable superset of `A ∩ E` whose excess has arbitrarily
small induced outer measure. -/
private lemma exists_generateFrom_superset_of_caratheodory_slice_diff_lt
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetSemiring 𝒜) (m : AddContent ℝ≥0∞ 𝒜)
    (hm_sigma : m.IsSigmaSubadditive)
    (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (hμ :
      μ = @AddContent.measure Ω 𝒜 (MeasurableSpace.generateFrom 𝒜) m h𝒜 le_rfl hm_sigma)
    {A E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.generateFrom 𝒜] E)
    (hμE : μ E < ∞)
    (hA : MeasurableSet[(inducedOuterMeasure (fun s _ ↦ m s)
      h𝒜.empty_mem addContent_empty).caratheodory] A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, MeasurableSet[MeasurableSpace.generateFrom 𝒜] T ∧ A ∩ E ⊆ T ∧
      inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty (T \ (A ∩ E)) <
        ENNReal.ofReal δ := by
  let ν : OuterMeasure Ω := inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty
  have hslice_meas : MeasurableSet[ν.caratheodory] (A ∩ E) := by
    -- The slice is Carathéodory-measurable because `A` is and `E` already lies in `σ(𝒜)`.
    exact hA.inter (AddContent.isCaratheodory_inducedOuterMeasure h𝒜 m E hE)
  have hνE : ν E < ∞ := by
    -- The induced outer measure agrees with `μ` on the measurable slice carrier `E`.
    rw [AddContent.inducedOuterMeasure_eq_measure_of_measurable h𝒜 m hm_sigma μ hμ hE]
    exact hμE
  have hνslice_lt_top : ν (A ∩ E) < ∞ := by
    -- Monotonicity transfers finiteness from `E` to the slice `A ∩ E`.
    exact lt_of_le_of_lt (ν.mono inter_subset_right) hνE
  have hlt : ν (A ∩ E) < ν (A ∩ E) + ENNReal.ofReal δ := by
    -- The positive error budget gives room to choose a nearly optimal semiring cover.
    exact ENNReal.lt_add_right hνslice_lt_top.ne ((ENNReal.ofReal_ne_zero_iff).2 hδ)
  rw [inducedOuterMeasure_eq_iInf_coverings (P := fun t ↦ t ∈ 𝒜)
    (fun t _ ↦ m t) h𝒜.empty_mem addContent_empty (A ∩ E)] at hlt
  have hνslice_eq :
      (⨅ (cover : ℕ → Set Ω) (hcover : ∀ n, cover n ∈ 𝒜) (_ : A ∩ E ⊆ ⋃ n, cover n),
        ∑' n, m (cover n)) = ν (A ∩ E) := by
    simpa [ν] using
      (inducedOuterMeasure_eq_iInf_coverings (P := fun t ↦ t ∈ 𝒜)
        (fun t _ ↦ m t) h𝒜.empty_mem addContent_empty (A ∩ E)).symm
  simp only [iInf_lt_iff, exists_prop] at hlt
  rcases hlt with ⟨s, hs_mem, hs_sub, hs_lt⟩
  have hs_lt' : ∑' n, m (s n) < ν (A ∩ E) + ENNReal.ofReal δ := by
    simpa [hνslice_eq] using hs_lt
  refine ⟨⋃ n, s n, ?_, hs_sub, ?_⟩
  · -- The union of semiring sets is measurable in `σ(𝒜)`.
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom (hs_mem n)
  · have hle_union : ν (⋃ n, s n) ≤ ∑' n, m (s n) := by
      -- Replace the outer measure of semiring members by the original content and use
      -- countable subadditivity.
      calc
        ν (⋃ n, s n) ≤ ∑' n, ν (s n) := measure_iUnion_le (μ := ν) s
        _ = ∑' n, m (s n) := by
              congr with n
              exact AddContent.inducedOuterMeasure_eq h𝒜 m hm_sigma (hs_mem n)
    have hadd := (OuterMeasure.isCaratheodory_iff ν).mp hslice_meas (⋃ n, s n)
    have hsplit : ν (⋃ n, s n) = ν ((⋃ n, s n) ∩ (A ∩ E)) + ν ((⋃ n, s n) \ (A ∩ E)) := by
      -- Carathéodory additivity splits the union into the slice and its excess.
      simpa [ν] using hadd
    have hsubset_eq : ((⋃ n, s n) ∩ (A ∩ E)) = A ∩ E := by
      exact inter_eq_right.mpr hs_sub
    have hcalc : ν (A ∩ E) + ν ((⋃ n, s n) \ (A ∩ E)) < ν (A ∩ E) + ENNReal.ofReal δ := by
      calc
        ν (A ∩ E) + ν ((⋃ n, s n) \ (A ∩ E))
            = ν ((⋃ n, s n) ∩ (A ∩ E)) + ν ((⋃ n, s n) \ (A ∩ E)) := by rw [hsubset_eq]
        _ = ν (⋃ n, s n) := hsplit.symm
        _ ≤ ∑' n, m (s n) := hle_union
        _ < ν (A ∩ E) + ENNReal.ofReal δ := hs_lt'
    exact (ENNReal.add_lt_add_iff_left hνslice_lt_top.ne).mp hcalc

/-- A Carathéodory-measurable set has a `generateFrom 𝒜`-measurable
upper hull with induced outer-measure-null excess. -/
private lemma exists_generateFrom_upper_hull_null_of_caratheodory_measurable
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetSemiring 𝒜) (m : AddContent ℝ≥0∞ 𝒜)
    (hm_sigma : m.IsSigmaSubadditive)
    (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (hμ :
      μ = @AddContent.measure Ω 𝒜 (MeasurableSpace.generateFrom 𝒜) m h𝒜 le_rfl hm_sigma)
    (hσ : μ.FiniteSpanningSetsIn 𝒜)
    {A : Set Ω}
    (hA : MeasurableSet[(inducedOuterMeasure (fun s _ ↦ m s)
      h𝒜.empty_mem addContent_empty).caratheodory] A) :
    ∃ Aplus, MeasurableSet[MeasurableSpace.generateFrom 𝒜] Aplus ∧ A ⊆ Aplus ∧
      inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty (Aplus \ A) = 0 := by
  let ν : OuterMeasure Ω := inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty
  let δ : ℕ → ℕ → ℝ := fun k n ↦ (((1 : ℝ) / (k + 1 : ℝ)) / 2) / 2 ^ n
  have hδ_pos : ∀ k n, 0 < δ k n := by
    intro k n
    dsimp [δ]
    positivity
  have hslice :
      ∀ k n, ∃ T, MeasurableSet[MeasurableSpace.generateFrom 𝒜] T ∧ A ∩ hσ.set n ⊆ T ∧
        ν (T \ (A ∩ hσ.set n)) < ENNReal.ofReal (δ k n) := by
    intro k n
    -- Approximate each finite-measure slice `A ∩ hσ.set n` with geometric budget `δ k n`.
    refine exists_generateFrom_superset_of_caratheodory_slice_diff_lt h𝒜 m hm_sigma μ hμ
      (MeasurableSpace.measurableSet_generateFrom (hσ.set_mem n)) (hσ.finite n) hA (hδ_pos k n)
  choose T hT_meas hT_subset hT_diff using hslice
  let Aseq : ℕ → Set Ω := fun k ↦ ⋃ n, T k n
  have hAseq_meas : ∀ k, MeasurableSet[MeasurableSpace.generateFrom 𝒜] (Aseq k) := by
    intro k
    -- Each approximating hull is a countable union of measurable slice supersets.
    exact MeasurableSet.iUnion fun n ↦ hT_meas k n
  have hA_subset_Aseq : ∀ k, A ⊆ Aseq k := by
    intro k x hxA
    -- Every point of `A` lies in some finite spanning set and hence in the corresponding slice
    -- hull.
    have hx_span : x ∈ ⋃ n, hσ.set n := by simp [hσ.spanning]
    rcases mem_iUnion.mp hx_span with ⟨n, hxn⟩
    exact mem_iUnion.2 ⟨n, hT_subset k n ⟨hxA, hxn⟩⟩
  have hAseq_diff_le : ∀ k, ν (Aseq k \ A) ≤ ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
    intro k
    have hsubset : (Aseq k \ A) ⊆ ⋃ n, (T k n \ (A ∩ hσ.set n)) := by
      -- A point outside `A` can only contribute to the excess coming from its originating slice.
      intro x hx
      rcases mem_iUnion.mp hx.1 with ⟨n, hxn⟩
      refine mem_iUnion.2 ⟨n, ?_⟩
      refine ⟨hxn, ?_⟩
      intro hxAhn
      exact hx.2 hxAhn.1
    calc
      ν (Aseq k \ A) ≤ ν (⋃ n, (T k n \ (A ∩ hσ.set n))) := ν.mono hsubset
      _ ≤ ∑' n, ν (T k n \ (A ∩ hσ.set n)) := measure_iUnion_le (μ := ν) _
      _ ≤ ∑' n, ENNReal.ofReal (δ k n) := by
            gcongr with n
            exact (hT_diff k n).le
      _ = ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
            have hδ_nonneg : ∀ n : ℕ, 0 ≤ δ k n := fun n ↦ (hδ_pos k n).le
            rw [← ENNReal.ofReal_tsum_of_nonneg hδ_nonneg
              (summable_geometric_two' ((1 : ℝ) / (k + 1 : ℝ)))]
            simpa [δ] using congrArg ENNReal.ofReal
              (tsum_geometric_two' ((1 : ℝ) / (k + 1 : ℝ)))
  refine ⟨⋂ k, Aseq k, MeasurableSet.iInter hAseq_meas, ?_, ?_⟩
  · -- Intersecting the measurable hulls preserves the inclusion `A ⊆ Aplus`.
    intro x hxA
    exact mem_iInter.2 fun k ↦ hA_subset_Aseq k hxA
  · -- The geometric bounds force the excess of the intersection to vanish.
    apply ENNReal.eq_zero_of_le_ofReal_inv_natSucc
    intro k
    refine le_trans (ν.mono ?_) (hAseq_diff_le k)
    intro x hx
    exact ⟨mem_iInter.mp hx.1 k, hx.2⟩

/-- A Carathéodory-measurable set has a `generateFrom 𝒜`-measurable
lower hull with induced outer-measure-null defect. -/
private lemma exists_generateFrom_lower_hull_null_of_caratheodory_measurable
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetSemiring 𝒜) (m : AddContent ℝ≥0∞ 𝒜)
    (hm_sigma : m.IsSigmaSubadditive)
    (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (hμ :
      μ = @AddContent.measure Ω 𝒜 (MeasurableSpace.generateFrom 𝒜) m h𝒜 le_rfl hm_sigma)
    (hσ : μ.FiniteSpanningSetsIn 𝒜)
    {A : Set Ω}
    (hA : MeasurableSet[(inducedOuterMeasure (fun s _ ↦ m s)
      h𝒜.empty_mem addContent_empty).caratheodory] A) :
    ∃ Aminus, MeasurableSet[MeasurableSpace.generateFrom 𝒜] Aminus ∧ Aminus ⊆ A ∧
      inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty (A \ Aminus) = 0 := by
  obtain ⟨B, hB_meas, hAc_subset_B, hB_diff_zero⟩ :=
    exists_generateFrom_upper_hull_null_of_caratheodory_measurable h𝒜 m hm_sigma μ hμ hσ
      (A := Aᶜ) (by simpa using hA.compl)
  refine ⟨Bᶜ, hB_meas.compl, ?_, ?_⟩
  · -- Complementing an upper hull of `Aᶜ` produces a lower hull of `A`.
    exact compl_subset_comm.mp hAc_subset_B
  · -- The missing part of the lower hull is exactly the excess of the upper hull of `Aᶜ`.
    have hset : A \ Bᶜ = B \ Aᶜ := by
      ext x
      simp [and_comm]
    rw [hset]
    exact hB_diff_zero

/-- Measurable lower and upper hulls with induced outer measure zero on each one-sided gap
form a sandwich whose total gap is null for the Carathéodory extension. -/
@[expose] def GenerateFromNullSandwich.ofNullGaps
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetSemiring 𝒜) (m : AddContent ℝ≥0∞ 𝒜)
    (hm_sigma : m.IsSigmaSubadditive)
    (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (hμ :
      μ = @AddContent.measure Ω 𝒜 (MeasurableSpace.generateFrom 𝒜) m h𝒜 le_rfl hm_sigma)
    {A : Set Ω} (Aminus Aplus : Set Ω)
    (hAminus_meas : MeasurableSet[MeasurableSpace.generateFrom 𝒜] Aminus)
    (hAplus_meas : MeasurableSet[MeasurableSpace.generateFrom 𝒜] Aplus)
    (hAminus_subset_A : Aminus ⊆ A) (hA_subset_Aplus : A ⊆ Aplus)
    (hAminus_diff_zero :
      inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty (A \ Aminus) = 0)
    (hAplus_diff_zero :
      inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty (Aplus \ A) = 0) :
    GenerateFromNullSandwich 𝒜 μ A := by
  refine ⟨Aminus, Aplus, hAminus_meas, hAplus_meas, hAminus_subset_A, hA_subset_Aplus, ?_⟩
  let ν : OuterMeasure Ω := inducedOuterMeasure (fun s _ ↦ m s) h𝒜.empty_mem addContent_empty
  have hgap_meas : MeasurableSet[MeasurableSpace.generateFrom 𝒜] (Aplus \ Aminus) :=
    hAplus_meas.diff hAminus_meas
  have hsubset :
      Aplus \ Aminus ⊆ (Aplus \ A) ∪ (A \ Aminus) := by
    -- The total gap is contained in the union of the two one-sided null gaps.
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inr ⟨hxA, hx.2⟩
    · exact Or.inl ⟨hx.1, hxA⟩
  have hν_gap_zero : ν (Aplus \ Aminus) = 0 := by
    -- The outer measure of the measurable gap is bounded by a union of two null sets.
    refine le_antisymm ?_ zero_le
    calc
      ν (Aplus \ Aminus) ≤ ν ((Aplus \ A) ∪ (A \ Aminus)) := ν.mono hsubset
      _ ≤ ν (Aplus \ A) + ν (A \ Aminus) := measure_union_le _ _
      _ = 0 := by rw [hAplus_diff_zero, hAminus_diff_zero, zero_add]
  -- Rewrite the induced outer measure of the measurable gap back to `μ`.
  calc
    μ (Aplus \ Aminus)
        = ν (Aplus \ Aminus) := by
            dsimp [ν]
            symm
            exact AddContent.inducedOuterMeasure_eq_measure_of_measurable h𝒜 m hm_sigma μ hμ
              hgap_meas
    _ = 0 := hν_gap_zero

/-- If the generated-space measure `μ` of a sigma-subadditive content has finite spanning
sets in the semiring, each set measurable for the induced outer measure's Carathéodory
sigma-algebra lies between two generated-measurable sets whose difference has `μ`-measure zero. -/
theorem AddContent.exists_generateFrom_nullSandwich
    {𝒜 : Set (Set Ω)} (h𝒜 : IsSetSemiring 𝒜) (m : AddContent ℝ≥0∞ 𝒜)
    (hm_sigma : m.IsSigmaSubadditive)
    (μ : @Measure Ω (MeasurableSpace.generateFrom 𝒜))
    (hμ :
      μ = @AddContent.measure Ω 𝒜 (MeasurableSpace.generateFrom 𝒜) m h𝒜 le_rfl hm_sigma)
    (hσ : μ.FiniteSpanningSetsIn 𝒜)
    {A : Set Ω}
    (hA : MeasurableSet[(inducedOuterMeasure (fun s _ ↦ m s)
      h𝒜.empty_mem addContent_empty).caratheodory] A) :
    Nonempty (GenerateFromNullSandwich 𝒜 μ A) := by
  obtain ⟨Aplus, hAplus_meas, hA_subset_Aplus, hAplus_diff_zero⟩ :=
    exists_generateFrom_upper_hull_null_of_caratheodory_measurable h𝒜 m hm_sigma μ hμ hσ hA
  obtain ⟨Aminus, hAminus_meas, hAminus_subset_A, hAminus_diff_zero⟩ :=
    exists_generateFrom_lower_hull_null_of_caratheodory_measurable h𝒜 m hm_sigma μ hμ hσ hA
  exact ⟨GenerateFromNullSandwich.ofNullGaps h𝒜 m hm_sigma μ hμ Aminus Aplus
    hAminus_meas hAplus_meas hAminus_subset_A hA_subset_Aplus
    hAminus_diff_zero hAplus_diff_zero⟩

end MeasureTheory
