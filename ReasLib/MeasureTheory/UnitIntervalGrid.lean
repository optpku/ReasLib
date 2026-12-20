/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Grid labels on the unit interval

A monotone grid from zero to one labels each point by the number of grid
points strictly below it. The zero fiber is the singleton `{0}`, and each
successor fiber is the half-open interval between adjacent grid points.
These fibers make the label map measurable.

Under the uniform measure on the unit interval, the label has zero mass
at zero and mass equal to the corresponding interval length at each
successor. The successor masses give the rates associated with the grid
cells in the Poisson construction.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

public section

open MeasureTheory
open scoped NNReal unitInterval

namespace unitInterval

/-- Counting the grid points strictly below `x` always produces a valid
index in the full grid because the terminal grid point is `1`. -/
private theorem gridLabel_card_lt {m : ℕ} (u : Fin (m + 1) → I)
    (h1 : u (Fin.last m) = 1) (x : I) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ u i < x).card < m + 1 := by
  -- Proof comment: the last grid point is `1`, so it can never lie strictly below a point of `I`.
  have hlast_not_mem :
      Fin.last m ∉ Finset.univ.filter fun i : Fin (m + 1) ↦ u i < x := by
    have hx_le_one : x ≤ (1 : I) := x.2.2
    have hnot_lt : ¬u (Fin.last m) < x := by
      rw [h1]
      exact not_lt_of_ge hx_le_one
    simp [hnot_lt]
  simpa using Finset.card_lt_univ_of_notMem hlast_not_mem

/-- The full-grid label of a point is the number of grid points lying
strictly below it. For a monotone grid, the half-open cells are exactly the successor fibers. -/
@[expose] noncomputable def fullGridLabel {m : ℕ} (u : Fin (m + 1) → I)
    (h1 : u (Fin.last m) = 1) : I → Fin (m + 1) :=
  fun x ↦
    ⟨(Finset.univ.filter fun i : Fin (m + 1) ↦ u i < x).card,
      by exact gridLabel_card_lt u h1 x⟩

/-- Any point in the half-open cell `(u i, u (i+1)]` receives the
successor label `i + 1`. -/
private theorem gridLabel_eq_succ_of_mem_Ioc {m : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h1 : u (Fin.last m) = 1) (i : Fin m) {x : I}
    (hx : u i.castSucc < x ∧ x ≤ u i.succ) :
    fullGridLabel u h1 x = i.succ := by
  -- Proof comment: monotonicity shows that the indices below `x` are exactly `0, …, i`.
  have hfilter :
      Finset.univ.filter (fun j : Fin (m + 1) ↦ u j < x) = Finset.Iic i.castSucc := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · intro hj
      by_contra hji
      have hij : i.succ ≤ j := by
        exact Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hji)
      have hux : x ≤ u j := le_trans hx.2 (hu hij)
      exact (not_lt_of_ge hux) hj
    · intro hj
      exact lt_of_le_of_lt (hu hj) hx.1
  apply Fin.ext
  simp [fullGridLabel, hfilter]

/-- If the full-grid label is `i + 1`, then the point lies in the
corresponding half-open cell `(u i, u (i+1)]`. -/
private theorem mem_Ioc_of_gridLabel_eq_succ {m : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h1 : u (Fin.last m) = 1) (i : Fin m) {x : I}
    (hx : fullGridLabel u h1 x = i.succ) :
    x ∈ Set.Ioc (u i.castSucc) (u i.succ) := by
  have hcard_eq :
      (Finset.univ.filter (fun j : Fin (m + 1) ↦ u j < x)).card = i.succ := by
    simpa [fullGridLabel] using congrArg Fin.val hx
  constructor
  · -- Proof comment: if `x` were at or below `u i`, then fewer than `i + 1` grid points could lie
    -- strictly below `x`, contradicting the label value.
    by_contra hx_le
    have hsubset :
        Finset.univ.filter (fun j : Fin (m + 1) ↦ u j < x) ⊆ Finset.Iio i.castSucc := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hj'
      have hij : i.castSucc ≤ j := le_of_not_gt hj'
      have hxuj : x ≤ u j := le_trans (not_lt.mp hx_le) (hu hij)
      exact (not_lt_of_ge hxuj) hj
    have hcard_le :
        (Finset.univ.filter (fun j : Fin (m + 1) ↦ u j < x)).card ≤ (Finset.Iio i.castSucc).card :=
      Finset.card_le_card hsubset
    simp [hcard_eq] at hcard_le
  · -- Proof comment: if `x` were strictly above `u (i + 1)`, then the first `i + 2` grid points
    -- would all lie below `x`, again contradicting the label value.
    by_contra hx_gt
    have hsubset :
        Finset.Iic i.succ ⊆ Finset.univ.filter (fun j : Fin (m + 1) ↦ u j < x) := by
      intro j hj
      have hj_le : j ≤ i.succ := by
        simpa only [Finset.mem_Iic] using hj
      have hjx : u j < x := lt_of_le_of_lt (hu hj_le) (lt_of_not_ge hx_gt)
      simp [hjx]
    have hcard_le :
        (Finset.Iic i.succ).card ≤
          (Finset.univ.filter (fun j : Fin (m + 1) ↦ u j < x)).card :=
      Finset.card_le_card hsubset
    simp [hcard_eq] at hcard_le

/-- The successor fiber of `fullGridLabel` is exactly the corresponding
half-open grid cell. -/
theorem gridLabel_preimage_succ {m : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h1 : u (Fin.last m) = 1) (i : Fin m) :
    fullGridLabel u h1 ⁻¹' ({i.succ} : Set (Fin (m + 1))) = Set.Ioc (u i.castSucc) (u i.succ) := by
  ext x
  constructor
  · intro hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    exact mem_Ioc_of_gridLabel_eq_succ u hu h1 i hx
  · intro hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact gridLabel_eq_succ_of_mem_Ioc u hu h1 i hx

/-- The zero fiber of the full-grid label is exactly the singleton
`{0}`. -/
theorem gridLabel_preimage_zero {m : ℕ} (u : Fin (m + 1) → I)
    (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1) :
    fullGridLabel u h1 ⁻¹' ({0} : Set (Fin (m + 1))) = ({0} : Set I) := by
  ext x
  constructor
  · intro hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    by_contra hx0
    have hx_pos : (0 : I) < x := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
    have hzero_mem :
        (0 : Fin (m + 1)) ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ u i < x := by
      have hu0x : u 0 < x := by
        simpa [h0] using hx_pos
      simp [hu0x]
    have hcard_pos :
        0 < (Finset.univ.filter fun i : Fin (m + 1) ↦ u i < x).card :=
      Finset.card_pos.mpr ⟨0, hzero_mem⟩
    have hcard_zero :
        (Finset.univ.filter fun i : Fin (m + 1) ↦ u i < x).card = 0 := by
      simpa [fullGridLabel] using congrArg Fin.val hx
    have hnot_pos :
        ¬0 <
          (Finset.univ.filter fun i : Fin (m + 1) ↦ u i < x).card := by
      simp [hcard_zero]
    exact hnot_pos hcard_pos
  · intro hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    apply Fin.ext
    have hfilter_empty :
        Finset.univ.filter (fun i : Fin (m + 1) ↦ u i < (0 : I)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact (not_lt_of_ge (u i).2.1) hi
    have hcard_zero :
        (Finset.univ.filter fun i : Fin (m + 1) ↦ u i < (0 : I)).card = 0 := by
      rw [hfilter_empty]
      simp
    simp [fullGridLabel]

/-- A full-grid label map is measurable once the singleton fibers have
been identified by the zero and successor cell descriptions. -/
theorem measurable_fullGridLabel {m : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1) :
    Measurable (fullGridLabel u h1) := by
  -- Proof comment: the codomain is finite, so it is enough to show that every singleton fiber is
  -- measurable, and those fibers are exactly `{0}` or one of the half-open grid cells.
  refine measurable_to_countable' ?_
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [gridLabel_preimage_zero u h0 h1]
    exact measurableSet_singleton 0
  · rw [gridLabel_preimage_succ u hu h1 j]
    exact measurableSet_Ioc

/-- The common law of a full-grid label under the uniform measure on `I`
is the pushforward PMF of `volume` along the full-grid label map. -/
@[expose] noncomputable def fullGridLabelPMF {m : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1) : PMF (Fin (m + 1)) :=
  @Measure.toPMF (Fin (m + 1)) _ _ _ ((volume : Measure I).map (fullGridLabel u h1))
    (Measure.isProbabilityMeasure_map (measurable_fullGridLabel u hu h0 h1).aemeasurable)

/-- The zero-mass of the full-grid label distribution vanishes because
the zero fiber is the singleton `{0}`, which has zero volume in `I`. -/
theorem fullGridLabel_toPMF_apply_zero {m : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1) :
    fullGridLabelPMF u hu h0 h1 0 = 0 := by
  -- Proof comment: rewrite the singleton mass by the zero-fiber identity and collapse the
  -- resulting singleton volume.
  change ((volume : Measure I).map (fullGridLabel u h1)) {_} = _
  rw [Measure.map_apply
    (measurable_fullGridLabel u hu h0 h1) (measurableSet_singleton 0)]
  rw [gridLabel_preimage_zero u h0 h1]
  simp

/-- Every successor mass of the full-grid label distribution is exactly
the volume of the corresponding half-open cell. -/
theorem fullGridLabel_toPMF_apply_succ {m : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1) (i : Fin m) :
    fullGridLabelPMF u hu h0 h1 i.succ =
      volume (Set.Ioc (u i.castSucc) (u i.succ)) := by
  -- Proof comment: the successor fiber was already identified as the corresponding half-open
  -- grid cell, so its label mass is that cell's volume.
  change ((volume : Measure I).map (fullGridLabel u h1)) {_} = _
  rw [Measure.map_apply
    (measurable_fullGridLabel u hu h0 h1) (measurableSet_singleton i.succ)]
  rw [gridLabel_preimage_succ u hu h1 i]

/-- The Poisson rate attached to a successor grid cell is exactly the
length of that half-open interval in `I`. -/
theorem fullGridLabelRateSuccEqIntervalLength {m : ℕ}
    (u : Fin (m + 1) → I) (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1) (i : Fin m) :
    (fullGridLabelPMF u hu h0 h1 i.succ).toNNReal =
      Real.toNNReal ((u i.succ : ℝ) - (u i.castSucc : ℝ)) := by
  -- Proof comment: the successor mass is the volume of the corresponding half-open interval in
  -- `I`, and `unitInterval.volume_Ioc` computes that volume as the interval length.
  rw [fullGridLabel_toPMF_apply_succ u hu h0 h1 i]
  have hnonneg : 0 ≤ (u i.succ : ℝ) - (u i.castSucc : ℝ) := by
    exact sub_nonneg.mpr (show (u i.castSucc : ℝ) ≤ u i.succ by exact hu (Fin.castSucc_le_succ i))
  rw [unitInterval.volume_Ioc]
  rw [ENNReal.ofReal_eq_coe_nnreal hnonneg]
  simp [Real.toNNReal_of_nonneg hnonneg]

end unitInterval
