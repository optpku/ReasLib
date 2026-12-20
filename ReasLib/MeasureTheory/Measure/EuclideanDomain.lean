/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang, ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Sets.Opens

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Volume on open Euclidean domains

For an open subset of `ℝ^d`, `VariationalRegularization.domainMeasure`
is the restriction of the `d`-dimensional Euclidean Hausdorff measure to
that subset. The measure lives on the ambient Euclidean space.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The restricted volume measure on an open domain `Ω ⊆ ℝ^d`. -/
@[expose]
def domainMeasure (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  (MeasureTheory.Measure.euclideanHausdorffMeasure d :
      MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- The defining restricted-volume formula for `domainMeasure`. -/
theorem domainMeasure_def (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    domainMeasure Ω =
      (MeasureTheory.Measure.euclideanHausdorffMeasure d :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- The domain measure on the whole Euclidean space equals Euclidean volume. -/
@[simp] lemma domainMeasure_top_eq_volume :
    domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) = MeasureTheory.volume := by
  simp [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- The restricted domain measure `domainMeasure Ω`
is finite on compact sets because it is a restriction of the Euclidean
Hausdorff measure. -/
instance domainMeasure_isFiniteMeasureOnCompacts
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    MeasureTheory.IsFiniteMeasureOnCompacts (domainMeasure Ω) := by
  -- Unfold `domainMeasure` once so the standard `restrict` instance applies.
  simpa [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    (inferInstance :
      MeasureTheory.IsFiniteMeasureOnCompacts
        ((MeasureTheory.MeasureSpace.volume :
            MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- An integrable nonnegative density on `Ω` has a
compact core inside `Ω` that captures all but an arbitrarily small tail
integral. -/
lemma exists_compact_tail_integral_lt
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : MeasureTheory.Integrable h (domainMeasure Ω))
    (h_nonneg : ∀ x, 0 ≤ h x)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsCompact K ∧
      ∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), h x ∂domainMeasure Ω < ε := by
  let ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    (domainMeasure Ω).withDensity fun x ↦ ENNReal.ofReal (h x)
  have hν_finite : MeasureTheory.IsFiniteMeasure ν := by
    -- The weighted measure is finite because `h` is integrable.
    simpa [ν] using MeasureTheory.isFiniteMeasure_withDensity_ofReal hInt.hasFiniteIntegral
  have hΩ_meas : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin d))) := Ω.2.measurableSet
  obtain ⟨K, hK_subset, hK_compact, _hK_closed, hK_tail⟩ :=
    hΩ_meas.exists_isCompact_isClosed_sdiff_lt
      (μ := ν)
      (by simp)
      (ε := ENNReal.ofReal ε)
      (by positivity)
  refine ⟨K, hK_subset, hK_compact, ?_⟩
  have h_nonneg_ae :
      0 ≤ᵐ[domainMeasure Ω] fun x ↦ h x :=
    Filter.Eventually.of_forall h_nonneg
  have hInt_restrict :
      MeasureTheory.Integrable h
        ((domainMeasure Ω).restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K)) := by
    -- Restrict the original integrable density to the tail region.
    exact hInt.restrict
  have h_tail_eq :
      ENNReal.ofReal
          (∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), h x ∂domainMeasure Ω) =
        ν (((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K)) := by
    -- Convert the tail integral to the weighted-measure mass of the same set.
    rw [MeasureTheory.withDensity_apply _ ((show
      MeasurableSet (((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K)) from
        hΩ_meas.diff hK_compact.isClosed.measurableSet))]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_restrict
      (MeasureTheory.ae_restrict_of_ae h_nonneg_ae)
  have h_tail_lt_ennreal :
      ENNReal.ofReal
          (∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), h x ∂domainMeasure Ω) <
        ENNReal.ofReal ε := by
    -- The compact approximation for the weighted measure is exactly the desired tail bound.
    simpa [h_tail_eq, ν] using hK_tail
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h_tail_lt_ennreal

open MeasureTheory Set Filter

/-- The restricted measure on an open Euclidean domain is dominated by ambient volume. -/
lemma domainMeasure_le_volume (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    domainMeasure Ω ≤ volume := by
  simpa only [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    (Measure.restrict_le_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (s := (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- For a function whose topological support lies in the open domain `Ω`, its
`eLpNorm` at any exponent agrees for the domain measure and ambient volume. -/
lemma eLpNorm_eq_domainMeasure_of_tsupport_subset
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {F : Type*}
    [TopologicalSpace F] [ESeminormedAddMonoid F]
    {f : EuclideanSpace ℝ (Fin d) → F}
    {p : ENNReal}
    (hsubset : tsupport f ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    MeasureTheory.eLpNorm f p (domainMeasure Ω) =
      MeasureTheory.eLpNorm f p MeasureTheory.volume := by
  have heq : (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator f = f := by
    funext x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · simp [hx]
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun htx ↦ hx (hsubset htx)
      simp [hx, hfx]
  calc
    _ = MeasureTheory.eLpNorm ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator f) p MeasureTheory.volume := by
      simpa only [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
        (MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := MeasureTheory.volume) (f := f) (p := p) (s := (Ω : Set (EuclideanSpace ℝ (Fin d))))
          Ω.2.measurableSet.nullMeasurableSet).symm
    _ = _ := by rw [heq]

/-- An ambient volume-integrable real function determines an `L¹` class on the open
Euclidean domain `Ω` by restricting the measure to `Ω`. -/
@[expose]
def restrictL1 (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f) :
    Lp ℝ 1 (domainMeasure Ω) :=
  (memLp_one_iff_integrable.2 (hf.mono_measure (domainMeasure_le_volume Ω))).toLp f

/-- The restricted `L¹` class agrees with the original function almost everywhere for
the domain measure. -/
lemma restrictL1_ae (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f) : restrictL1 Ω f hf =ᵐ[domainMeasure Ω] f := by
  simpa only [restrictL1] using
    (memLp_one_iff_integrable.2 (hf.mono_measure (domainMeasure_le_volume Ω))).coeFn_toLp

/-- The distance from a domain `L¹` class to the restriction of an ambient integrable
function is the domain integral of their pointwise difference in norm, using any
almost-everywhere representative of the first class. -/
lemma dist_restrictL1_eq_integral (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : Lp ℝ 1 (domainMeasure Ω)) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g)
    (hu : u =ᵐ[domainMeasure Ω] f) :
    dist u (restrictL1 Ω g hg) = ∫ x, ‖f x - g x‖ ∂domainMeasure Ω := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u (restrictL1 Ω g hg), hu, restrictL1_ae Ω g hg]
    with x hx huf hgf
  simp only [hx, Pi.sub_apply, huf, hgf]

/-- For two ambient integrable functions, the distance from a domain `L¹` class represented
by the first to the restriction of the second is bounded by their ambient integral error. -/
lemma dist_restrictL1_le_integral (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : Lp ℝ 1 (domainMeasure Ω)) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hu : u =ᵐ[domainMeasure Ω] f) :
    dist u (restrictL1 Ω g hg) ≤ ∫ x, ‖f x - g x‖ := by
  rw [dist_restrictL1_eq_integral Ω u hg hu]
  exact integral_mono_measure (domainMeasure_le_volume Ω)
    (.of_forall fun x ↦ norm_nonneg _) (hf.sub hg).norm

/-- On an open domain of finite measure, a pointwise bound on the norm of the difference
of two ambient integrable functions bounds the distance of their restricted `L¹` classes
by that bound times the domain mass. -/
lemma dist_restrictL1_le_uniform (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (domainMeasure Ω)] {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    {B : ℝ} (hB : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖f x - g x‖ ≤ B) :
    dist (restrictL1 Ω f hf) (restrictL1 Ω g hg) ≤ (domainMeasure Ω univ).toReal * B := by
  rw [dist_restrictL1_eq_integral Ω _ hg (restrictL1_ae Ω f hf)]
  have ha : ∀ᵐ x ∂domainMeasure Ω, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa only [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (ae_restrict_mem Ω.2.measurableSet :
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))))
  have hb := integral_mono_ae ((hf.sub hg).norm.mono_measure (domainMeasure_le_volume Ω))
    (integrable_const B) (ha.mono fun x hx ↦ hB x hx)
  simpa [measureReal_def] using hb

end VariationalRegularization
