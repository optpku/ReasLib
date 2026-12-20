/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.BoxIntegral.Riemann
import ReasLib.MeasureTheory.MeasurableFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Almost-everywhere continuity of Riemann-integrable functions

A real-valued Riemann-integrable function on a finite-dimensional box is
continuous within its closed hull at almost every point. The proof compares
Riemann sums with different tags on the same partition to show that the set
of points with oscillation above any positive threshold has measure zero.
On `[0, 1]`, this also gives almost-everywhere measurability for Lebesgue
measure restricted to the interval.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 4.
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace BoxIntegral

section

variable {ι : Type*} {I : Box ι}

/-- Retag the member boxes with prescribed points in their closed hulls, keeping the underlying
prepartition and the tags off the prepartition. -/
private def retaggedWith [DecidableEq (Box ι)] (π : TaggedPrepartition I)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J ∈ π, τ J ∈ Box.Icc J) : TaggedPrepartition I :=
  π.retag (fun J ↦ if J ∈ π.boxes then τ J else J.upper) (by
    intro J
    by_cases hJ : J ∈ π.boxes
    · simpa only [ite_eq_left hJ] using hτ J hJ
    · simpa only [ite_eq_right hJ] using J.upper_mem_Icc)

/-- On member boxes, retagging uses the prescribed replacement. -/
private lemma retaggedWith_tag_of_mem [DecidableEq (Box ι)] (π : TaggedPrepartition I)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J ∈ π, τ J ∈ Box.Icc J)
    {J : Box ι} (hJ : J ∈ π) : (retaggedWith π τ hτ).tag J = τ J := by
  unfold retaggedWith
  rw [TaggedPrepartition.retag_tag_of_mem _ _ _ hJ, ite_eq_left (show J ∈ π.boxes from hJ)]

/-- Replacing the tags on member boxes keeps every tag in the ambient closed hull. -/
private lemma retaggedWith_tag_mem_Icc [DecidableEq (Box ι)] (π : TaggedPrepartition I)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J ∈ π, τ J ∈ Box.Icc J) (J : Box ι) :
    (if J ∈ π.boxes then τ J else π.tag J) ∈ Box.Icc I := by
  have hTag : (retaggedWith π τ hτ).tag J = if J ∈ π.boxes then τ J else π.tag J := by
    by_cases hJ : J ∈ π.boxes
    · rw [retaggedWith_tag_of_mem π τ hτ hJ, ite_eq_left hJ]
    · rw [ite_eq_right hJ]
      unfold retaggedWith
      exact TaggedPrepartition.retag_tag_of_not_mem _ _ _ hJ
  rw [← hTag]
  exact (retaggedWith π τ hτ).tag_mem_Icc J

/-- A point with positive oscillation inside `(Box.Icc I)`
forces every `nhdsWithin` neighborhood to contain a pair of points with a comparably large value
gap. -/
private lemma highOscillation_exists_pair_of_mem_nhdsWithin {g : (ι → ℝ) → ℝ} {η : ℝ}
    (hη : 0 < η) {x : ι → ℝ}
    (hx : ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) x) {s : Set (ι → ℝ)}
    (hs : s ∈ nhdsWithin x (Box.Icc I)) :
    ∃ u ∈ s, ∃ v ∈ s, η / 2 ≤ |g u - g v| := by
  by_contra hpair
  push Not at hpair
  have hsImage : g '' s ∈ (nhdsWithin x (Box.Icc I)).map g := by
    -- The chosen neighborhood contributes one admissible image set in the infimum defining
    -- `oscillationWithin`.
    rw [Filter.mem_map]
    exact Filter.mem_of_superset hs (fun y hy ↦ Set.mem_image_of_mem g hy)
  have hdiam_le : Metric.ediam (g '' s) ≤ ENNReal.ofReal (η / 2) := by
    -- If every pair in `s` has gap `< η / 2`, then the diameter of `g '' s` is at most `η / 2`.
    rw [Metric.ediam_image_le_iff]
    intro u hu v hv
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (le_of_lt <| by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hpair u hu v hv)
  have hosc_le : oscillationWithin g (Box.Icc I) x ≤ ENNReal.ofReal (η / 2) :=
    (biInf_le Metric.ediam hsImage).trans hdiam_le
  have hhalf_lt : ENNReal.ofReal (η / 2) < ENNReal.ofReal η := by
    rw [ENNReal.ofReal_lt_ofReal_iff hη]
    linarith
  -- This contradicts the assumed lower bound on the oscillation at `x`.
  exact (not_lt_of_ge hx) (lt_of_le_of_lt hosc_le hhalf_lt)

variable [Fintype ι]

/-- Retagging within the closed hulls of the member boxes preserves the Riemann base-set condition
when the constant gauge radius is doubled. -/
private lemma retaggedWith_memBaseSetRiemannOfConst [DecidableEq (Box ι)]
    (π : TaggedPrepartition I) {c : NNReal} {r : ℝ} (hr : 0 < r) (hr2 : 0 < r / 2)
    (hπ : IntegrationParams.Riemann.MemBaseSet I c (fun _ ↦ ⟨r / 2, hr2⟩) π)
    (τ : Box ι → ι → ℝ) (hτ : ∀ J ∈ π, τ J ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I c (fun _ ↦ ⟨r, hr⟩) (retaggedWith π τ hτ) := by
  unfold retaggedWith
  exact π.retag_memBaseSet_riemann hr hr2 hπ _ _

/-- One common fine Riemann partition controls the integral sums from
two arbitrary boxwise retaggings of that partition. -/
private lemma integralSum_twoRetaggings_le_of_riemannIntegrable
    {g : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : TaggedPrepartition I,
      π.IsPartition ∧
      IntegrationParams.Riemann.MemBaseSet I I.distortion
        (hf.convergenceR (ε / 2) I.distortion) π ∧
      ∀ τ₁ τ₂ : Box ι → ι → ℝ,
        (∀ J ∈ π, τ₁ J ∈ Box.Icc J) →
        (∀ J ∈ π, τ₂ J ∈ Box.Icc J) →
        ‖∑ J ∈ π.boxes, volume.toBoxAdditive.toSMul J (g (τ₁ J) - g (τ₂ J))‖ ≤ ε := by
  classical
  let r : ℝ := hf.convergenceR (ε / 2) I.distortion 0
  have hr : 0 < r := (hf.convergenceR (ε / 2) I.distortion 0).2
  have hr2 : 0 < r / 2 := half_pos hr
  let rhalf : (ι → ℝ) → Set.Ioi (0 : ℝ) := fun _ ↦ ⟨r / 2, hr2⟩
  -- Choose one partition subordinate to the half-radius gauge.
  obtain ⟨π, hπhalf, hπp⟩ :=
    IntegrationParams.exists_memBaseSet_isPartition IntegrationParams.Riemann
      I le_rfl rhalf
  have hconst :
      ∀ x : ι → ℝ,
        hf.convergenceR (ε / 2) I.distortion x =
          hf.convergenceR (ε / 2) I.distortion 0 := by
    -- For the Riemann filter, the convergence gauge is constant in the tag.
    intro x
    exact hf.convergenceR_cond (ε / 2) I.distortion rfl x
  refine ⟨π, hπp, ?_, ?_⟩
  · -- The half-radius partition is automatically subordinate to the larger convergence radius.
    refine hπhalf.mono (I := I) le_rfl le_rfl ?_
    intro x hx
    rw [hconst x]
    change (r / 2 : ℝ) ≤ r
    linarith
  · intro τ₁ τ₂ hτ₁ hτ₂
    let π₁ : TaggedPrepartition I := retaggedWith π τ₁ hτ₁
    let π₂ : TaggedPrepartition I := retaggedWith π τ₂ hτ₂
    have hπ₁_const :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (fun _ : ι → ℝ ↦ ⟨r, hr⟩) π₁ := by
      -- Retagging inside each box preserves the base-set condition after doubling the radius.
      simpa [π₁] using
        retaggedWith_memBaseSetRiemannOfConst (π := π) hr hr2 hπhalf τ₁ hτ₁
    have hπ₂_const :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (fun _ : ι → ℝ ↦ ⟨r, hr⟩) π₂ := by
      -- The same transport argument applies to the second retagging.
      simpa [π₂] using
        retaggedWith_memBaseSetRiemannOfConst (π := π) hr hr2 hπhalf τ₂ hτ₂
    have hπ₁ :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (hf.convergenceR (ε / 2) I.distortion) π₁ := by
      refine hπ₁_const.mono (I := I) le_rfl le_rfl ?_
      intro x hx
      rw [hconst x]
    have hπ₂ :
        IntegrationParams.Riemann.MemBaseSet I I.distortion
          (hf.convergenceR (ε / 2) I.distortion) π₂ := by
      refine hπ₂_const.mono (I := I) le_rfl le_rfl ?_
      intro x hx
      rw [hconst x]
    have hUnion : π₁.iUnion = π₂.iUnion := by
      -- Retagging does not change the underlying prepartition, hence the covered set is unchanged.
      change π₁.toPrepartition.iUnion = π₂.toPrepartition.iUnion
      simp only [π₁, π₂, retaggedWith, TaggedPrepartition.retag_toPrepartition]
    have hdist :
        dist (integralSum g volume.toBoxAdditive.toSMul π₁)
          (integralSum g volume.toBoxAdditive.toSMul π₂) ≤ ε := by
      have hhalf : 0 < ε / 2 := half_pos hε
      have :=
        hf.dist_integralSum_le_of_memBaseSet hhalf hhalf hπ₁ hπ₂ hUnion
      simpa [add_halves] using this
    rw [dist_eq_norm] at hdist
    have hsum :
        integralSum g volume.toBoxAdditive.toSMul π₁ -
            integralSum g volume.toBoxAdditive.toSMul π₂ =
          ∑ J ∈ π.boxes, volume.toBoxAdditive.toSMul J (g (τ₁ J) - g (τ₂ J)) := by
      -- Expand both integral sums over the same boxes and rewrite each term with `map_sub`.
      unfold integralSum
      rw [show π₁.boxes = π.boxes by simp [π₁, retaggedWith],
        show π₂.boxes = π.boxes by simp [π₂, retaggedWith],
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro J hJ
      rw [retaggedWith_tag_of_mem (π := π) (τ := τ₁) (hτ := hτ₁) hJ,
        retaggedWith_tag_of_mem (π := π) (τ := τ₂) (hτ := hτ₂) hJ]
      simpa using ((volume.toBoxAdditive.toSMul J).map_sub (g (τ₁ J)) (g (τ₂ J))).symm
    rw [← hsum]
    exact hdist

/-- The union of all partition-box boundaries, together with the outer
boundary of the ambient ambient box, is null for `volume.restrict (Box.Icc I)`. -/
private lemma measure_partitionBoundary_eq_zero (π : TaggedPrepartition I) :
    (volume.restrict (Box.Icc I))
      ((⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) ∪
        ((Box.Icc I) \ Box.Ioo I)) = 0 := by
  have hbox_zero :
      ∀ J ∈ π.boxes, (volume.restrict (Box.Icc I)) (Box.Icc J \ Box.Ioo J) = 0 := by
    intro J hJ
    have hsubset : Box.Icc J \ Box.Ioo J ⊆ (Box.Icc I) := by
      intro x hx
      exact Box.le_iff_Icc.1 (π.le_of_mem' J hJ) hx.1
    have hdiff_ae :
        Box.Icc J \ Box.Ioo J =ᵐ[volume] Box.Ioo J \ Box.Ioo J :=
      (Box.Ioo_ae_eq_Icc J).symm.diff Filter.EventuallyEq.rfl
    calc
      (volume.restrict (Box.Icc I)) (Box.Icc J \ Box.Ioo J) =
          volume (Box.Icc J \ Box.Ioo J) := Measure.restrict_eq_self volume hsubset
      _ = 0 := by
            have hself : Box.Ioo J \ Box.Ioo J = (∅ : Set (ι → ℝ)) := by
              ext x
              simp
            calc
              volume (Box.Icc J \ Box.Ioo J) =
                  volume (Box.Ioo J \ Box.Ioo J) := measure_congr hdiff_ae
              _ = volume (∅ : Set (ι → ℝ)) := by rw [hself]
              _ = 0 := measure_empty
  have hboxes_zero :
      (volume.restrict (Box.Icc I)) (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) = 0 := by
    have hcount : ((↑π.boxes : Set (Box ι))).Countable := Set.to_countable _
    exact (measure_biUnion_null_iff (μ := volume.restrict (Box.Icc I)) hcount).2 hbox_zero
  have hambient_zero :
      (volume.restrict (Box.Icc I)) ((Box.Icc I) \ Box.Ioo I) = 0 := by
    have hdiff_ae :
        (Box.Icc I) \ Box.Ioo I =ᵐ[volume]
          Box.Ioo I \ Box.Ioo I :=
      (Box.Ioo_ae_eq_Icc I).symm.diff Filter.EventuallyEq.rfl
    calc
      (volume.restrict (Box.Icc I)) ((Box.Icc I) \ Box.Ioo I) =
          volume ((Box.Icc I) \ Box.Ioo I) :=
            Measure.restrict_eq_self volume (by intro x hx; exact hx.1)
      _ = 0 := by
            have hself :
                Box.Ioo I \ Box.Ioo I = (∅ : Set (ι → ℝ)) := by
              ext x
              simp
            calc
              volume ((Box.Icc I) \ Box.Ioo I) =
                  volume (Box.Ioo I \ Box.Ioo I) :=
                    measure_congr hdiff_ae
              _ = volume (∅ : Set (ι → ℝ)) := by rw [hself]
              _ = 0 := measure_empty
  -- The total exceptional set is the union of two null pieces.
  exact measure_union_null hboxes_zero hambient_zero

/-- The strict low-oscillation locus on the ambient box is open. -/
private lemma isOpen_lowOscillationSet {g : (ι → ℝ) → ℝ} {η : ℝ} :
    IsOpen {y | oscillationWithin g (Box.Icc I) y < ENNReal.ofReal η} := by
  refine EMetric.isOpen_iff.mpr ?_
  intro x hx
  have hx' : oscillationWithin g (Box.Icc I) x < ENNReal.ofReal η := by
    simpa using hx
  obtain ⟨ε, hxε, hεη⟩ := exists_between hx'
  have hsingle :
      ∀ z ∈ ({x} : Set (ι → ℝ)), oscillationWithin g (Box.Icc I) z < ε := by
    intro z hz
    simpa [Set.mem_singleton_iff.mp hz] using hxε
  have hcompact : IsCompact ({x} : Set (ι → ℝ)) := isCompact_singleton
  rcases hcompact.uniform_oscillationWithin (D := (Box.Icc I)) hsingle with
    ⟨δ, hδ, hδosc⟩
  refine ⟨ENNReal.ofReal (δ / 2), by simpa using ENNReal.ofReal_pos.2 (half_pos hδ), ?_⟩
  intro y hy
  have hy' : edist y x < ENNReal.ofReal (δ / 2) := by
    simpa using hy
  have hball :
      g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ (Box.Icc I)) ∈
        (nhdsWithin y (Box.Icc I)).map g := by
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin _
        (Metric.eball_mem_nhds _ (ENNReal.ofReal_pos.2 (half_pos hδ)))) ?_
    intro z hz
    exact Set.mem_image_of_mem g ⟨hz.2, hz.1⟩
  have hsubset :
      Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ (Box.Icc I) ⊆
        Metric.eball x (ENNReal.ofReal δ) ∩ (Box.Icc I) := by
    intro z hz
    refine ⟨?_, hz.2⟩
    have htriangle : edist z x ≤ edist z y + edist y x := edist_triangle _ _ _
    have hsum :
        edist z y + edist y x < ENNReal.ofReal δ := by
      have hsum' := ENNReal.add_lt_add hz.1 hy'
      have hadd :
          ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr
        ring
      exact hadd ▸ hsum'
    exact lt_of_le_of_lt htriangle hsum
  have hosc_le :
      oscillationWithin g (Box.Icc I) y ≤
        Metric.ediam (g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ (Box.Icc I))) :=
    biInf_le Metric.ediam hball
  have hdiam_le :
      Metric.ediam (g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ (Box.Icc I))) ≤ ε := by
    have himage :
        g '' (Metric.eball y (ENNReal.ofReal (δ / 2)) ∩ (Box.Icc I)) ⊆
          g '' (Metric.eball x (ENNReal.ofReal δ) ∩ (Box.Icc I)) := by
      intro w hw
      rcases hw with ⟨z, hz, rfl⟩
      exact Set.mem_image_of_mem g (hsubset hz)
    exact (Metric.ediam_mono himage).trans (hδosc x (by simp))
  simpa using lt_of_le_of_lt (hosc_le.trans hdiam_le) hεη

/-- The fixed-threshold high-oscillation set on the ambient box is
compact. -/
private lemma isCompact_highOscillationSet {g : (ι → ℝ) → ℝ} {η : ℝ} :
    IsCompact {y | y ∈ (Box.Icc I) ∧
      ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) y} := by
  have hopen : IsOpen {y | oscillationWithin g (Box.Icc I) y < ENNReal.ofReal η} :=
    isOpen_lowOscillationSet (g := g)
  have hrepr :
      {y | y ∈ (Box.Icc I) ∧ ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) y} =
        (Box.Icc I) \ {y | oscillationWithin g (Box.Icc I) y < ENNReal.ofReal η} := by
    ext y
    simp [not_lt]
  rw [hrepr]
  exact I.isCompact_Icc.of_isClosed_subset
    (I.isCompact_Icc.isClosed.sdiff hopen) Set.sdiff_subset

/-- The fixed-threshold bad set records where the oscillation of `g`
on the ambient box is at least `η`. -/
private def highOscillationSet (I : Box ι) (g : (ι → ℝ) → ℝ) (η : ℝ) : Set (ι → ℝ) :=
  {y | y ∈ (Box.Icc I) ∧ ENNReal.ofReal η ≤ oscillationWithin g (Box.Icc I) y}

/-- The interior of a finite-coordinate box is open. -/
private lemma isOpen_boxIoo (J : Box ι) : IsOpen (Box.Ioo J) := by
  -- `Box.Ioo J` is a finite-coordinate product of open intervals.
  change IsOpen (Set.pi Set.univ (fun i : ι => Set.Ioo (J.lower i) (J.upper i)))
  exact isOpen_set_pi (Set.toFinite (s := (Set.univ : Set ι))) (fun _ _ => isOpen_Ioo)

/-- If a bad point lies in the interior of a box, then that box admits
an ordered pair of tags whose value gap is at least `η / 2`. -/
private lemma existsOrderedPairInBox_of_mem_highOscillationSet {g : (ι → ℝ) → ℝ} {η : ℝ}
    (hη : 0 < η) {J : Box ι} {x : ι → ℝ}
    (hx : x ∈ highOscillationSet I g η ∩ Box.Ioo J) :
    ∃ u ∈ Box.Icc J, ∃ v ∈ Box.Icc J, η / 2 ≤ g u - g v := by
  have hnhds : Box.Ioo J ∈ nhdsWithin x (Box.Icc I) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_boxIoo J).mem_nhds hx.2)
  -- Apply the oscillation witness lemma on the box interior around the bad point.
  obtain ⟨u, hu, v, hv, huv⟩ :=
    highOscillation_exists_pair_of_mem_nhdsWithin (g := g) hη hx.1.2 hnhds
  by_cases hvu : g v ≤ g u
  · -- If `g u` is the larger value, keep the pair in this order.
    refine ⟨u, (Box.Ioo_subset_Icc J) hu, v, (Box.Ioo_subset_Icc J) hv, ?_⟩
    simpa [abs_of_nonneg (sub_nonneg.mpr hvu)] using huv
  · -- Otherwise swap the witnesses so the difference is nonnegative.
    have huv_lt : g u < g v := lt_of_not_ge hvu
    refine ⟨v, (Box.Ioo_subset_Icc J) hv, u, (Box.Ioo_subset_Icc J) hu, ?_⟩
    simpa [abs_of_neg (sub_neg.mpr huv_lt)] using huv

/-- For each fixed threshold `η > 0`, the set where the oscillation of
an integrable box-side function is at least `η` has zero restricted volume. -/
private lemma measureHighOscillationSet_eq_zero_of_riemannIntegrable
    {g : (ι → ℝ) → ℝ}
    (hg : Integrable I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul)
    {η : ℝ} (hη : 0 < η) :
    (volume.restrict (Box.Icc I)) (highOscillationSet I g η) = 0 := by
  classical
  let μI : Measure (ι → ℝ) := volume.restrict (Box.Icc I)
  let K : Set (ι → ℝ) := highOscillationSet I g η
  have hKcompact : IsCompact K := by
    simpa [K, highOscillationSet] using isCompact_highOscillationSet (g := g) (η := η)
  have hHullFinite : volume (Box.Icc I) < ⊤ := I.measure_Icc_lt_top volume
  have hKFinite : μI K < ⊤ := by
    rw [show μI K = volume K from Measure.restrict_eq_self volume (fun _ hx ↦ hx.1)]
    exact (measure_mono (show K ⊆ Box.Icc I from fun _ hx ↦ hx.1)).trans_lt hHullFinite
  by_cases hK : μI K = 0
  · exact hK
  · exfalso
    have hKreal_pos : 0 < μI.real K := ENNReal.toReal_pos hK hKFinite.ne
    obtain ⟨ε, hεpos, hεlt⟩ := exists_between (mul_pos (half_pos hη) hKreal_pos)
    obtain ⟨π, hπp, hπmem, hretag⟩ :=
      integralSum_twoRetaggings_le_of_riemannIntegrable (g := g) hg hεpos
    have hπhen : π.IsHenstock := hπmem.isHenstock rfl
    let boundary : Set (ι → ℝ) :=
      (⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)) ∪ ((Box.Icc I) \ Box.Ioo I)
    have hboundary_zero : μI boundary = 0 := by
      simpa [μI, boundary] using measure_partitionBoundary_eq_zero π
    let πBad : TaggedPrepartition I :=
      π.filter fun J => ((K \ boundary) ∩ Box.Ioo J).Nonempty
    have hKdiff_subset : K \ boundary ⊆ πBad.iUnion := by
      -- Remove the null boundary set so each remaining bad point lies in the interior of one box.
      intro x hx
      have hxK : x ∈ K := hx.1
      have hxIcc : x ∈ (Box.Icc I) := hxK.1
      have hxNotBoundary : x ∉ boundary := hx.2
      have hxIooI : x ∈ Box.Ioo I := by
        by_contra hxNotIooI
        exact hxNotBoundary (Or.inr ⟨hxIcc, hxNotIooI⟩)
      have hxI : x ∈ I := I.Ioo_subset_coe hxIooI
      have hπp' : π.toPrepartition.IsPartition := hπp
      rcases ExistsUnique.exists (hπp'.existsUnique hxI) with ⟨J, hJπ, hxJ⟩
      have hxIooJ : x ∈ Box.Ioo J := by
        have hxIccJ : x ∈ Box.Icc J := Box.coe_subset_Icc hxJ
        by_contra hxNotIooJ
        apply hxNotBoundary
        left
        refine Set.mem_iUnion.2 ⟨J, Set.mem_iUnion.2 ⟨hJπ, ?_⟩⟩
        exact ⟨hxIccJ, hxNotIooJ⟩
      have hJbad : J ∈ πBad := by
        exact π.mem_filter.2 ⟨hJπ, ⟨x, ⟨hx, hxIooJ⟩⟩⟩
      exact πBad.subset_iUnion hJbad hxJ
    have hKdiff_real : μI.real (K \ boundary) = μI.real K :=
      congrArg ENNReal.toReal (measure_sdiff_null (μ := μI) (s := K) hboundary_zero)
    have hwitness :
        ∀ J ∈ πBad, ∃ u ∈ Box.Icc J, ∃ v ∈ Box.Icc J, η / 2 ≤ g u - g v := by
      intro J hJ
      obtain ⟨x, hx, hxIooJ⟩ := (π.mem_filter.1 hJ).2
      exact existsOrderedPairInBox_of_mem_highOscillationSet hη ⟨hx.1, hxIooJ⟩
    choose hi hhi lo hlo hgap using hwitness
    -- Use the ordered witnesses on selected boxes and keep the Henstock tags elsewhere.
    let τHi : Box ι → ι → ℝ := fun J ↦ if hJ : J ∈ πBad then hi J hJ else π.tag J
    let τLo : Box ι → ι → ℝ := fun J ↦ if hJ : J ∈ πBad then lo J hJ else π.tag J
    have hτHi_box : ∀ J ∈ π, τHi J ∈ Box.Icc J := by
      intro J hJ
      by_cases hBad : J ∈ πBad
      · simpa [τHi, hBad] using hhi J hBad
      · simpa [τHi, hBad] using hπhen J hJ
    have hτLo_box : ∀ J ∈ π, τLo J ∈ Box.Icc J := by
      intro J hJ
      by_cases hBad : J ∈ πBad
      · simpa [τLo, hBad] using hlo J hBad
      · simpa [τLo, hBad] using hπhen J hJ
    have hgap_oriented : ∀ J ∈ πBad, η / 2 ≤ g (τHi J) - g (τLo J) := by
      intro J hJ
      simpa [τHi, τLo, hJ] using hgap J hJ
    let term : Box ι → ℝ :=
      fun J ↦ volume.toBoxAdditive.toSMul J (g (τHi J) - g (τLo J))
    have hterm_nonneg : ∀ J ∈ π.boxes, 0 ≤ term J := by
      -- Every box contributes a nonnegative amount, and non-bad boxes contribute exactly `0`.
      intro J hJπ
      by_cases hJbad : J ∈ πBad
      · have hvol_nonneg : 0 ≤ volume.toBoxAdditive J := by
          rw [MeasureTheory.Measure.toBoxAdditive_apply]
          exact measureReal_nonneg
        have hgap_nonneg : 0 ≤ g (τHi J) - g (τLo J) := by
          exact le_trans (le_of_lt (half_pos hη)) (hgap_oriented J hJbad)
        simpa [term, BoxAdditiveMap.toSMul_apply, smul_eq_mul] using
          mul_nonneg hvol_nonneg hgap_nonneg
      · simp [term, τLo, τHi, hJbad]
    have hUnionSubset : πBad.iUnion ⊆ Box.Icc I :=
      πBad.toPrepartition.iUnion_subset.trans Box.coe_subset_Icc
    have hUnionFinite : μI πBad.iUnion < ⊤ := by
      rw [show μI πBad.iUnion = volume πBad.iUnion from
        Measure.restrict_eq_self volume hUnionSubset]
      exact (measure_mono hUnionSubset).trans_lt hHullFinite
    have hmeasure_selected :
        μI.real πBad.iUnion = ∑ J ∈ πBad.boxes, volume.toBoxAdditive J := by
      -- The selected union is contained in the ambient closed hull.
      rw [show μI.real πBad.iUnion = volume.real πBad.iUnion from
            congrArg ENNReal.toReal (Measure.restrict_eq_self volume hUnionSubset)]
      change volume.real πBad.toPrepartition.iUnion =
        ∑ J ∈ πBad.toPrepartition.boxes, volume.toBoxAdditive J
      rw [πBad.toPrepartition.measure_iUnion_toReal volume]
      simp only [Measure.toBoxAdditive_apply]
    have hKdiff_real_le : μI.real (K \ boundary) ≤ μI.real πBad.iUnion :=
      ENNReal.toReal_mono hUnionFinite.ne (measure_mono hKdiff_subset)
    have hterm_lower :
        ∀ J ∈ πBad.boxes, (η / 2) * volume.toBoxAdditive J ≤ term J := by
      -- Each selected box contributes at least `(η / 2) * volume(J)`.
      intro J hJ
      have hJbad : J ∈ πBad := hJ
      have hvol_nonneg : 0 ≤ volume.toBoxAdditive J := by
        rw [MeasureTheory.Measure.toBoxAdditive_apply]
        exact measureReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left (hgap_oriented J hJbad) hvol_nonneg
      simpa [term, BoxAdditiveMap.toSMul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
        using hmul
    have hsum_selected_le_all :
        ∑ J ∈ πBad.boxes, term J ≤ ∑ J ∈ π.boxes, term J := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun J hJ ↦ (π.mem_filter.1 hJ).1)
        (fun J hJπ _ ↦ hterm_nonneg J hJπ)
    have hsum_lower :
        (η / 2) * μI.real K ≤ ∑ J ∈ π.boxes, term J := by
      calc
        (η / 2) * μI.real K = (η / 2) * μI.real (K \ boundary) := by rw [hKdiff_real]
        _ ≤ (η / 2) * μI.real πBad.iUnion := by
          exact mul_le_mul_of_nonneg_left hKdiff_real_le (le_of_lt (half_pos hη))
        _ = ∑ J ∈ πBad.boxes, (η / 2) * volume.toBoxAdditive J := by
          rw [hmeasure_selected, Finset.mul_sum]
        _ ≤ ∑ J ∈ πBad.boxes, term J := Finset.sum_le_sum hterm_lower
        _ ≤ ∑ J ∈ π.boxes, term J := hsum_selected_le_all
    have hsum_bound :
        ‖∑ J ∈ π.boxes, term J‖ ≤ ε := by
      exact hretag τHi τLo hτHi_box hτLo_box
    have hsum_nonneg : 0 ≤ ∑ J ∈ π.boxes, term J := Finset.sum_nonneg hterm_nonneg
    rw [Real.norm_of_nonneg hsum_nonneg] at hsum_bound
    have hstrict : ε < ∑ J ∈ π.boxes, term J := lt_of_lt_of_le hεlt hsum_lower
    exact (not_lt_of_ge hsum_bound) hstrict

/-- A real-valued Riemann integrable function on a finite-coordinate box is continuous within the
closed hull of the box almost everywhere for restricted Lebesgue volume. -/
theorem Integrable.ae_continuousWithinAt_of_riemann {g : (ι → ℝ) → ℝ}
    (hg : Integrable I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul) :
    ∀ᵐ y ∂(volume.restrict (Box.Icc I)), ContinuousWithinAt g (Box.Icc I) y := by
  -- Nullity at every positive reciprocal threshold gives zero oscillation almost everywhere.
  have hmem : ∀ᵐ y ∂(volume.restrict (Box.Icc I)), y ∈ (Box.Icc I) :=
    self_mem_ae_restrict I.measurableSet_Icc
  have hthreshold :
      ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict (Box.Icc I)),
        y ∉ highOscillationSet I g (1 / (n + 1 : ℝ)) := by
    intro n
    -- Each reciprocal threshold bad set has measure zero by the fixed-threshold lemma.
    exact MeasureTheory.compl_mem_ae_iff.2 <|
      measureHighOscillationSet_eq_zero_of_riemannIntegrable (g := g) hg (by positivity)
  have hall :
      ∀ᵐ y ∂(volume.restrict (Box.Icc I)),
        ∀ n : ℕ, y ∉ highOscillationSet I g (1 / (n + 1 : ℝ)) :=
    eventually_countable_forall.2 hthreshold
  filter_upwards [hmem, hall] with y hyBox hyAll
  have hoscZero : oscillationWithin g (Box.Icc I) y = 0 := by
    by_contra hoscZero
    set ω := oscillationWithin g (Box.Icc I) y with hω
    have hωne : ω ≠ 0 := by simpa [ω] using hoscZero
    by_cases htop : ω = ⊤
    · -- Infinite oscillation already puts `y` in the first threshold bad set.
      have hyBad : y ∈ highOscillationSet I g (1 / ((0 : ℕ) + 1 : ℝ)) := by
        refine ⟨hyBox, ?_⟩
        have hone : (1 : ENNReal) ≤ oscillationWithin g (Box.Icc I) y := by
          rw [← hω, htop]
          exact le_top
        simpa using hone
      exact hyAll 0 hyBad
    · have hωtoRealPos : 0 < ω.toReal := ENNReal.toReal_pos hωne htop
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hωtoRealPos
      have hyBad : y ∈ highOscillationSet I g (1 / (n + 1 : ℝ)) := by
        refine ⟨hyBox, ?_⟩
        rw [← hω, ENNReal.ofReal_le_iff_le_toReal htop]
        exact le_of_lt hn
      exact hyAll n hyBad
  -- Zero oscillation is exactly the box-side continuity criterion.
  exact (OscillationWithin.eq_zero_iff_continuousWithinAt g hyBox).1 hoscZero

end

/-- Continuity of the lifted function on the one-dimensional box model
is equivalent to continuity of the original function on `[0,1]` at the transported point. -/
private lemma continuousWithinAt_funUnique_iff {f : ℝ → ℝ} {y : Fin 1 → ℝ}
    (hy : y ∈ (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one))) :
    ContinuousWithinAt (fun z : Fin 1 → ℝ ↦ f (z 0)) (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)) y ↔
      ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) (y 0) := by
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have hmem : ∀ z : Fin 1 → ℝ, z ∈ (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)) ↔ e z ∈ (Set.Icc (0 : ℝ) 1) := by
    intro z
    -- The unique coordinate records exactly the interval-membership constraints.
    rw [Box.Icc_def]
    simp [e, Set.mem_Icc, Pi.le_def]
  let eSub : (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)) ≃ₜ (Set.Icc (0 : ℝ) 1) := e.subtype hmem
  have hy' : y 0 ∈ (Set.Icc (0 : ℝ) 1) := by
    rw [Box.Icc_def] at hy
    simpa [Set.mem_Icc, Pi.le_def] using hy
  have heSub : eSub ⟨y, hy⟩ = ⟨y 0, hy'⟩ := by
    rfl
  -- Pass to the subtype restrictions so both continuity statements live on homeomorphic spaces.
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hy]
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hy']
  have hcomp :
      (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)).domRestrict (fun z : Fin 1 → ℝ ↦ f (z 0)) =
        (Set.Icc (0 : ℝ) 1).domRestrict f ∘ eSub := by
    funext x
    rfl
  rw [hcomp]
  simpa only [heSub] using
    (eSub.comp_continuousAt_iff' ((Set.Icc (0 : ℝ) 1).domRestrict f) ⟨y, hy⟩)

/-- Almost-everywhere continuity on `[0,1]` is equivalent to
almost-everywhere continuity of the lifted function on the one-dimensional box model. -/
private lemma aeContinuousWithinAtFunUniqueIff {f : ℝ → ℝ} :
    (∀ᵐ y ∂(volume.restrict (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one))),
      ContinuousWithinAt (fun z : Fin 1 → ℝ ↦ f (z 0)) (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)) y) ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) x := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hpreimage : e ⁻¹' (Set.Icc (0 : ℝ) 1) = (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)) := by
    ext y
    constructor
    · intro hy
      rw [Box.Icc_def]
      simpa [e, Set.mem_Icc, Pi.le_def] using hy
    · intro hy
      rw [Box.Icc_def] at hy
      simpa [e, Set.mem_Icc, Pi.le_def] using hy
  have hmap : Measure.map e (volume.restrict (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one))) = (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    calc
      Measure.map e (volume.restrict (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one))) =
          Measure.map e (volume.restrict (e ⁻¹' (Set.Icc (0 : ℝ) 1))) := by
            rw [hpreimage]
      _ = (Measure.map e volume).restrict (Set.Icc (0 : ℝ) 1) := by
            simpa using (e.restrict_map volume (Set.Icc (0 : ℝ) 1)).symm
      _ = volume.restrict (Set.Icc (0 : ℝ) 1) := by
            exact congrArg (fun μ => μ.restrict (Set.Icc (0 : ℝ) 1))
              ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).map_eq)
      _ = (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
            rfl
  constructor
  · intro hc
    rw [← hmap]
    have hbox : ∀ᵐ y ∂(volume.restrict (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one))), y ∈ (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)) :=
      self_mem_ae_restrict (Box.ofRealInterval 0 1 zero_lt_one).measurableSet_Icc
    -- Push the box-side continuity statement through the measurable equivalence.
    refine (e.measurableEmbedding.ae_map_iff).2 ?_
    filter_upwards [hbox, hc] with y hy hyc
    exact (continuousWithinAt_funUnique_iff (f := f) hy).1 hyc
  · intro hc
    rw [← hmap] at hc
    have hbox : ∀ᵐ y ∂(volume.restrict (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one))), y ∈ (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one)) :=
      self_mem_ae_restrict (Box.ofRealInterval 0 1 zero_lt_one).measurableSet_Icc
    have hpull :
        ∀ᵐ y ∂(volume.restrict (Box.Icc (Box.ofRealInterval 0 1 zero_lt_one))),
          ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) (e y) :=
      (e.measurableEmbedding.ae_map_iff).1 hc
    -- Pull the interval-side continuity statement back to the box model.
    filter_upwards [hbox, hpull] with y hy hyc
    exact (continuousWithinAt_funUnique_iff (f := f) hy).2 hyc

/-- Riemann integrability on the unit interval implies continuity within that interval almost
everywhere for restricted Lebesgue volume. -/
theorem RiemannIntegrableOnUnitInterval.ae_continuousWithinAt {f : ℝ → ℝ}
    (hf : RiemannIntegrableOnUnitInterval f) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ContinuousWithinAt f (Set.Icc 0 1) x :=
  aeContinuousWithinAtFunUniqueIff.mp (Integrable.ae_continuousWithinAt_of_riemann hf)

/-- A Riemann integrable real function on the unit interval is Lebesgue measurable there,
expressed as almost-everywhere measurability for the restricted measure. -/
theorem RiemannIntegrableOnUnitInterval.aemeasurable {f : ℝ → ℝ}
    (hf : RiemannIntegrableOnUnitInterval f) :
    AEMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_ae_continuousWithinAt isClosed_Icc.measurableSet hf.ae_continuousWithinAt

end BoxIntegral
