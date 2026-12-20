/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Coupling
public import Mathlib.Probability.CDF
import ReasLib.MeasureTheory.Measure.Stieltjes.Quantile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Ordered couplings of real laws from their quantiles

If the CDF of `ν₂` is pointwise at most the CDF of `ν₁`, the corresponding quantile
of `ν₁` is at most that of `ν₂` at each level in `(0, 1)`. Evaluating both quantiles
at a common uniform level gives a coupling with marginals `ν₁` and `ν₂` that assigns
probability one to pairs `(x, y)` with `x ≤ y`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory

/-- The restricted Lebesgue measure on `(0,1)` is a probability
measure. -/
private theorem isProbabilityMeasure_openUnitIntervalRestrict :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  -- Proof comment: the open unit interval has Lebesgue measure `1`, so its restriction is a
  -- probability measure.
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  simp [Real.volume_Ioo]

/-- Use Lebesgue measure on `(0,1)` as the common source law for the
real quantile construction. -/
private def openUnitIntervalLaw : ProbabilityMeasure ℝ :=
  ⟨(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1),
    isProbabilityMeasure_openUnitIntervalRestrict⟩

/-- For `u ∈ (0,1)`, the cdf superlevel set defining the quantile is
nonempty. -/
private lemma cdfQuantileSuperlevel_nonempty
    (ν : ProbabilityMeasure ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Set.Nonempty {x : ℝ | u ≤ ProbabilityTheory.cdf (ν : Measure ℝ) x} := by
  -- Proof comment: because the cdf tends to `1` at `+∞`, some point reaches level `u`.
  have hmem : Set.Ioi u ∈ nhds (1 : ℝ) := Ioi_mem_nhds hu.2
  have hEventual :
      ∀ᶠ x in Filter.atTop, u < ProbabilityTheory.cdf (ν : Measure ℝ) x :=
    (ProbabilityTheory.tendsto_cdf_atTop (μ := (ν : Measure ℝ))) hmem
  obtain ⟨x, hx⟩ := Filter.Eventually.exists hEventual
  exact ⟨x, le_of_lt hx⟩

/-- For `u ∈ (0,1)`, the cdf superlevel set defining the quantile is
bounded below. -/
private lemma cdfQuantileSuperlevel_bddBelow
    (ν : ProbabilityMeasure ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    BddBelow {x : ℝ | u ≤ ProbabilityTheory.cdf (ν : Measure ℝ) x} := by
  -- Proof comment: because the cdf tends to `0` at `-∞`, a far-left point stays below level `u`
  -- and therefore lower-bounds the whole superlevel set by monotonicity.
  have hmem : Set.Iio u ∈ nhds (0 : ℝ) := Iio_mem_nhds hu.1
  have hEventual :
      ∀ᶠ x in Filter.atBot, ProbabilityTheory.cdf (ν : Measure ℝ) x < u :=
    (ProbabilityTheory.tendsto_cdf_atBot (μ := (ν : Measure ℝ))) hmem
  obtain ⟨x, hx⟩ := Filter.Eventually.exists hEventual
  refine ⟨x, ?_⟩
  intro y hy
  by_contra hxy
  have hyx : y < x := lt_of_not_ge hxy
  have hFy : u ≤ ProbabilityTheory.cdf (ν : Measure ℝ) y := hy
  have hFyx :
      ProbabilityTheory.cdf (ν : Measure ℝ) y ≤
        ProbabilityTheory.cdf (ν : Measure ℝ) x :=
    (ProbabilityTheory.monotone_cdf (μ := (ν : Measure ℝ))) (le_of_lt hyx)
  exact not_lt_of_ge (hFy.trans hFyx) hx

/-- The real quantile is almost everywhere measurable on the open unit
interval source law. -/
private lemma aemeasurable_cdfQuantile (ν : ProbabilityMeasure ℝ) :
    AEMeasurable ((cdf (ν : Measure ℝ)).quantile) (openUnitIntervalLaw : Measure ℝ) := by
  -- Proof comment: monotonicity on `(0,1)` gives measurability after restricting Lebesgue
  -- measure to that interval.
  simpa [openUnitIntervalLaw] using
    (aemeasurable_restrict_of_monotoneOn
      (μ := (volume : Measure ℝ)) (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
      ((cdf (ν : Measure ℝ)).quantile_monotoneOn
        (tendsto_cdf_atBot (ν : Measure ℝ)) (tendsto_cdf_atTop (ν : Measure ℝ))))

/-- Intersecting `Ioc (0,y]` with the source interval `(0,1)` has
Lebesgue mass `y` whenever `0 ≤ y ≤ 1`. -/
private lemma volume_Ioc_inter_openUnitInterval
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (volume : Measure ℝ) (Set.Ioc (0 : ℝ) y ∩ Set.Ioo (0 : ℝ) 1) = ENNReal.ofReal y := by
  by_cases hy : y = 1
  · -- Proof comment: at the right endpoint, the intersection is exactly `(0,1)`.
    subst hy
    have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x
      constructor
      · intro hx
        exact hx.2
      · intro hx
        exact ⟨⟨hx.1, hx.2.le⟩, hx⟩
    rw [hset, Real.volume_Ioo]
    norm_num
  · have hylt : y < 1 := lt_of_le_of_ne hy1 hy
    have hset : Set.Ioc (0 : ℝ) y ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) y := by
      ext x
      constructor
      · intro hx
        exact hx.1
      · intro hx
        refine ⟨hx, ⟨hx.1, lt_of_le_of_lt hx.2 hylt⟩⟩
    -- Proof comment: away from the endpoint `1`, the intersection does not change the interval.
    rw [hset, Real.volume_Ioc]
    simp

/-- Pushing the open-unit-interval source law forward by the real
quantile recovers the target probability measure. -/
private lemma map_cdfQuantile_eq (ν : ProbabilityMeasure ℝ) :
    ((openUnitIntervalLaw.mapAEMeasurable (aemeasurable_cdfQuantile ν) : ProbabilityMeasure ℝ) :
      Measure ℝ) = (ν : Measure ℝ) := by
  apply MeasureTheory.Measure.eq_of_cdf
  ext x
  calc
    ProbabilityTheory.cdf
        ((openUnitIntervalLaw.mapAEMeasurable (aemeasurable_cdfQuantile ν) : ProbabilityMeasure ℝ) :
          Measure ℝ) x
        = ((openUnitIntervalLaw.mapAEMeasurable (aemeasurable_cdfQuantile ν) : ProbabilityMeasure ℝ)
            (Set.Iic x) : ℝ) := by
              rw [ProbabilityTheory.cdf_eq_real, ProbabilityMeasure.measureReal_eq_coe_coeFn]
    _ = (openUnitIntervalLaw (((cdf (ν : Measure ℝ)).quantile) ⁻¹' Set.Iic x) : ℝ) := by
          rw [ProbabilityMeasure.map_apply openUnitIntervalLaw (aemeasurable_cdfQuantile ν)
            measurableSet_Iic]
    _ = (openUnitIntervalLaw : Measure ℝ).real (((cdf (ν : Measure ℝ)).quantile) ⁻¹' Set.Iic x) := by
          rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
    _ = (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).real
          (((cdf (ν : Measure ℝ)).quantile) ⁻¹' Set.Iic x)) := by
          rfl
    _ = (volume : Measure ℝ).real
          (((cdf (ν : Measure ℝ)).quantile) ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1) := by
          rw [MeasureTheory.measureReal_restrict_apply' measurableSet_Ioo]
    _ = (volume : Measure ℝ).real
          (Set.Ioc (0 : ℝ) (ProbabilityTheory.cdf (ν : Measure ℝ) x) ∩ Set.Ioo (0 : ℝ) 1) := by
          have hset :
              ((cdf (ν : Measure ℝ)).quantile) ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 =
                Set.Ioc (0 : ℝ) (ProbabilityTheory.cdf (ν : Measure ℝ) x) ∩
                  Set.Ioo (0 : ℝ) 1 := by
            ext u
            constructor
            · intro hu
              rcases hu with ⟨huQuantile, huIoo⟩
              refine ⟨⟨huIoo.1, ?_⟩, huIoo⟩
              exact ((cdf (ν : Measure ℝ)).quantile_le_iff
                (tendsto_cdf_atBot (ν : Measure ℝ)) (tendsto_cdf_atTop (ν : Measure ℝ)) huIoo.1 huIoo.2).1 huQuantile
            · intro hu
              rcases hu with ⟨huIoc, huIoo⟩
              refine ⟨((cdf (ν : Measure ℝ)).quantile_le_iff
                (tendsto_cdf_atBot (ν : Measure ℝ)) (tendsto_cdf_atTop (ν : Measure ℝ)) huIoo.1 huIoo.2).2 huIoc.2, huIoo⟩
          rw [hset]
    _ = ProbabilityTheory.cdf (ν : Measure ℝ) x := by
          rw [MeasureTheory.measureReal_def,
            volume_Ioc_inter_openUnitInterval
              (ProbabilityTheory.cdf_nonneg (μ := (ν : Measure ℝ)) x)
              (ProbabilityTheory.cdf_le_one (μ := (ν : Measure ℝ)) x)]
          exact ENNReal.toReal_ofReal
            (ProbabilityTheory.cdf_nonneg (μ := (ν : Measure ℝ)) x)

/-- Cdf order implies pointwise quantile order on the common
open-unit-interval source law. -/
private lemma cdfQuantile_le_of_cdf_le
    {ν1 ν2 : ProbabilityMeasure ℝ}
    (hcdf : ∀ x : ℝ,
      ProbabilityTheory.cdf (ν2 : Measure ℝ) x ≤
        ProbabilityTheory.cdf (ν1 : Measure ℝ) x)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (cdf (ν1 : Measure ℝ)).quantile u ≤ (cdf (ν2 : Measure ℝ)).quantile u := by
  -- Proof comment: the second quantile already reaches level `u` for `ν₂`, and the cdf order
  -- upgrades that same level bound to `ν₁`.
  apply (cdf (ν1 : Measure ℝ)).quantile_le_of_le (tendsto_cdf_atBot _) hu.1
  calc
    u ≤ ProbabilityTheory.cdf (ν2 : Measure ℝ) ((cdf (ν2 : Measure ℝ)).quantile u) :=
      ((cdf (ν2 : Measure ℝ)).quantile_spec
        (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) hu.1 hu.2).2
    _ ≤ ProbabilityTheory.cdf (ν1 : Measure ℝ) ((cdf (ν2 : Measure ℝ)).quantile u) :=
      hcdf _

/-- If the CDF of `ν2` is pointwise at most the CDF of `ν1`, there is a joint law
with first marginal `ν1`, second marginal `ν2`, and mass one on pairs `(x, y)` with `x ≤ y`. -/
theorem existsOrderedRealCoupling_of_cdf_le
    {ν1 ν2 : ProbabilityMeasure ℝ}
    (hcdf : ∀ x : ℝ,
      ProbabilityTheory.cdf (ν2 : Measure ℝ) x ≤
        ProbabilityTheory.cdf (ν1 : Measure ℝ) x) :
    ∃ ψ : ProbabilityMeasure (ℝ × ℝ),
      IsCoupling ψ ν1 ν2 ∧
        (ψ : Measure (ℝ × ℝ)) {z | z.1 ≤ z.2} = 1 := by
  -- The two quantiles are evaluated at the same uniform level.
  let pairQuantile : ℝ → ℝ × ℝ := fun u ↦ ((cdf (ν1 : Measure ℝ)).quantile u, (cdf (ν2 : Measure ℝ)).quantile u)
  let ψ : ProbabilityMeasure (ℝ × ℝ) :=
    openUnitIntervalLaw.mapAEMeasurable ((aemeasurable_cdfQuantile ν1).prodMk
      (aemeasurable_cdfQuantile ν2))
  refine ⟨ψ, ?_, ?_⟩
  · rw [isCoupling_iff]
    constructor
    · -- Proof comment: the first marginal is the first quantile pushforward, which recovers `ν₁`.
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map Prod.fst (Measure.map pairQuantile (openUnitIntervalLaw : Measure ℝ)) =
        (ν1 : Measure ℝ)
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((aemeasurable_cdfQuantile ν1).prodMk (aemeasurable_cdfQuantile ν2))]
      exact map_cdfQuantile_eq ν1
    · -- Proof comment: the second marginal is identical after projecting to the other coordinate.
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map Prod.snd (Measure.map pairQuantile (openUnitIntervalLaw : Measure ℝ)) =
        (ν2 : Measure ℝ)
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        ((aemeasurable_cdfQuantile ν1).prodMk (aemeasurable_cdfQuantile ν2))]
      exact map_cdfQuantile_eq ν2
  · -- Proof comment: the cdf inequality gives pointwise quantile order on `(0,1)`, so the mapped
    -- coupling has full mass on the ordered set.
    rw [show (ψ : Measure (ℝ × ℝ)) =
      Measure.map pairQuantile (openUnitIntervalLaw : Measure ℝ) by rfl]
    have hOrderedSet :
        MeasurableSet ({z : ℝ × ℝ | z.1 ≤ z.2} : Set (ℝ × ℝ)) := by
      exact measurableSet_le measurable_fst measurable_snd
    rw [Measure.map_apply_of_aemeasurable
      ((aemeasurable_cdfQuantile ν1).prodMk (aemeasurable_cdfQuantile ν2)) hOrderedSet]
    have hsource :
        (openUnitIntervalLaw : Measure ℝ)
            (pairQuantile ⁻¹' ({z : ℝ × ℝ | z.1 ≤ z.2} : Set (ℝ × ℝ))) = 1 := by
      have hsubset :
          Set.Ioo (0 : ℝ) 1 ⊆
            pairQuantile ⁻¹' ({z : ℝ × ℝ | z.1 ≤ z.2} : Set (ℝ × ℝ)) := by
        intro u hu
        change (cdf (ν1 : Measure ℝ)).quantile u ≤ (cdf (ν2 : Measure ℝ)).quantile u
        exact cdfQuantile_le_of_cdf_le hcdf hu
      have hfull :
          (openUnitIntervalLaw : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 1 := by
        change ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1) = 1
        rw [Measure.restrict_apply_self]
        simp [Real.volume_Ioo]
      refine le_antisymm MeasureTheory.prob_le_one ?_
      calc
        1 = (openUnitIntervalLaw : Measure ℝ) (Set.Ioo (0 : ℝ) 1) := hfull.symm
        _ ≤ (openUnitIntervalLaw : Measure ℝ)
              (pairQuantile ⁻¹' ({z : ℝ × ℝ | z.1 ≤ z.2} : Set (ℝ × ℝ))) :=
            measure_mono hsubset
    exact hsource

end ProbabilityTheory
