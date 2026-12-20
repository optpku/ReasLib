/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation.Approximation
public import ReasLib.Topology.Instances.EReal.Uniformity
public import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Uniform convergence of total-variation approximations

On a finite-measure open domain, the smooth-norm and Huber approximations
converge uniformly to distributional total variation on every subset of
`L¹` as their positive parameters tend to zero. The extended-distance bounds
are controlled by `β * Vol(Ω)` and `(ε / 2) * Vol(Ω)`, respectively,
independently of the function being approximated.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

open scoped VariationalRegularization.Approximation

/-- The extended distance from total variation to the smooth norm approximation is smaller
than any threshold exceeding `β * Vol(Ω)` on a finite-measure domain. -/
private lemma smoothNormApproxTotalVariation_edist_lt_of_smallError
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β)
    {δ : ENNReal}
    (_hδ : 0 < δ)
    (hsmall :
      ENNReal.ofReal (β * (domainMeasure Ω Set.univ).toReal) < δ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    edist (totalVariation f) (J_β β f) < δ := by
  -- Feed the smooth additive source window directly into the ordered `EReal` distance bridge.
  rcases smoothNormApproxTotalVariation_orderBounds β hβ f with ⟨hlower, hupper⟩
  have hbound :
      edist (totalVariation f) (J_β β f) ≤
        ENNReal.ofReal (β * (domainMeasure Ω Set.univ).toReal) :=
    EReal.edist_le_of_nonneg_le_add
      (a := totalVariation f)
      (b := J_β β f)
      (c := β * (domainMeasure Ω Set.univ).toReal)
      (totalVariation_nonneg f)
      hlower
      hupper
      (by positivity)
  exact lt_of_le_of_lt hbound hsmall

/-- The extended distance from total variation to the Huber approximation is smaller
than any threshold exceeding `(ε / 2) * Vol(Ω)` on a finite-measure domain. -/
private lemma huberApproxTotalVariation_edist_lt_of_smallError
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (ε : ℝ)
    (hε : 0 < ε)
    {δ : ENNReal}
    (_hδ : 0 < δ)
    (hsmall :
      ENNReal.ofReal ((ε / 2) * (domainMeasure Ω Set.univ).toReal) < δ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    edist (totalVariation f) (J_ε ε f) < δ := by
  -- Rewrite the subtraction-form Huber window as an additive bound, then apply the same bridge.
  let err : EReal := (((ε / 2) * (domainMeasure Ω Set.univ).toReal : ℝ) : EReal)
  rcases huberApproxTotalVariation_orderBounds ε hε f with ⟨hlower, hupper⟩
  have hadd :
      totalVariation f ≤
        J_ε ε f + err := by
    have herr_bot : err ≠ ⊥ := by
      simpa [err, EReal.coe_mul] using
        (EReal.coe_ne_bot ((ε / 2) * (domainMeasure Ω Set.univ).toReal))
    have herr_top : err ≠ ⊤ := by
      simpa [err, EReal.coe_mul] using
        (EReal.coe_ne_top ((ε / 2) * (domainMeasure Ω Set.univ).toReal))
    simpa [err] using
      (EReal.sub_le_iff_le_add (Or.inl herr_bot) (Or.inl herr_top)).1 hlower
  have hbound :
      edist (J_ε ε f) (totalVariation f) ≤
        ENNReal.ofReal ((ε / 2) * (domainMeasure Ω Set.univ).toReal) :=
    EReal.edist_le_of_nonneg_le_add
      (a := J_ε ε f)
      (b := totalVariation f)
      (c := (ε / 2) * (domainMeasure Ω Set.univ).toReal)
      (huberApproxTotalVariation_nonneg ε f)
      hupper
      hadd
      (by positivity)
  exact lt_of_le_of_lt (by simpa [edist_comm] using hbound) hsmall

/-- On a finite-measure domain, the smooth norm approximation to total variation converges
uniformly to total variation on every subset of `L¹(Ω)` as `β` tends to zero from above. -/
theorem smoothNormApproxTotalVariation_tendstoUniformlyOn
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) :
    TendstoUniformlyOn
      smoothNormApproxTotalVariation
      totalVariation
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      S := by
  -- Reduce uniform convergence to eventual `edist` control and feed in the smooth small-error
  -- companion lemma.
  rw [EMetric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hscalar :
      Filter.Tendsto
        (fun β : ℝ ↦ β * (domainMeasure Ω Set.univ).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (0 * (domainMeasure Ω Set.univ).toReal)) :=
    (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
  have hofReal :
      Filter.Tendsto
        (fun β : ℝ ↦ ENNReal.ofReal (β * (domainMeasure Ω Set.univ).toReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (ENNReal.ofReal (0 * (domainMeasure Ω Set.univ).toReal))) := by
    -- The scalar error term tends to `0`, so its `ofReal` image is eventually smaller than `δ`.
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hscalar
  have hsmall :
      ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ENNReal.ofReal (β * (domainMeasure Ω Set.univ).toReal) < δ := by
    simpa only [Set.mem_ofPred_eq] using
      hofReal.eventually (Iio_mem_nhds (by simpa using hδ))
  filter_upwards [self_mem_nhdsWithin, hsmall] with β hβ hsmallβ f hf
  exact smoothNormApproxTotalVariation_edist_lt_of_smallError
    β hβ hδ hsmallβ f

/-- On a finite-measure domain, the extended distance from total variation to the smooth
norm approximation eventually lies below any positive threshold uniformly on `S` as `β → 0⁺`. -/
theorem smoothNormApproxTotalVariation_tendstoUniformlyOn_edist
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) :
    ∀ δ : ENNReal,
      0 < δ →
        ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∀ f, f ∈ S → edist (totalVariation f) (smoothNormApproxTotalVariation β f) < δ := by
  simpa [EMetric.tendstoUniformlyOn_iff] using smoothNormApproxTotalVariation_tendstoUniformlyOn S

/-- On a finite-measure domain, the Huber approximation to total variation converges
uniformly to total variation on every subset of `L¹(Ω)` as `ε` tends to zero from above. -/
theorem huberApproxTotalVariation_tendstoUniformlyOn
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) :
    TendstoUniformlyOn
      huberApproxTotalVariation
      totalVariation
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      S := by
  -- The Huber convergence proof is the same filter wrapper, now using the Huber small-error
  -- companion lemma.
  rw [EMetric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hscalar :
      Filter.Tendsto
        (fun ε : ℝ ↦ (ε / 2) * (domainMeasure Ω Set.univ).toReal)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((0 / 2) * (domainMeasure Ω Set.univ).toReal)) :=
    ((continuous_id.div_const (2 : ℝ)).mul continuous_const).continuousAt.continuousWithinAt
  have hofReal :
      Filter.Tendsto
        (fun ε : ℝ ↦ ENNReal.ofReal ((ε / 2) * (domainMeasure Ω Set.univ).toReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (ENNReal.ofReal ((0 / 2) * (domainMeasure Ω Set.univ).toReal))) := by
    -- As `ε → 0⁺`, the Huber scalar error term also tends to `0`.
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hscalar
  have hsmall :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ENNReal.ofReal ((ε / 2) * (domainMeasure Ω Set.univ).toReal) < δ := by
    simpa only [Set.mem_ofPred_eq] using
      hofReal.eventually (Iio_mem_nhds (by simpa using hδ))
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsmallε f hf
  exact huberApproxTotalVariation_edist_lt_of_smallError
    ε hε hδ hsmallε f

/-- On a finite-measure domain, the extended distance from total variation to the Huber
approximation eventually lies below any positive threshold uniformly on `S` as `ε → 0⁺`. -/
theorem huberApproxTotalVariation_tendstoUniformlyOn_edist
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (S : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) :
    ∀ δ : ENNReal,
      0 < δ →
        ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∀ f, f ∈ S → edist (totalVariation f) (huberApproxTotalVariation ε f) < δ := by
  simpa [EMetric.tendstoUniformlyOn_iff] using huberApproxTotalVariation_tendstoUniformlyOn S

end VariationalRegularization
