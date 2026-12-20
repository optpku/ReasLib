/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Linarith
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Dirac laws from almost sure equality of independent variables

Two independent, identically distributed random variables in a second-countable
metric space have a Dirac common law if they agree almost surely. Independence
and almost sure equality force every measurable set to have law mass zero or
one. Second countability then gives a point carrying all the mass.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type v} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
variable [BorelSpace E]

/-- If two independent, identically distributed random variables agree almost surely, then their
common law is a Dirac mass. -/
theorem ProbabilityTheory.IndepFun.exists_map_eq_dirac_of_identDistrib_of_ae_eq
    {Y Z : Ω → E}
    (hYZ_ident : IdentDistrib Y Z μ μ)
    (hYZ_indep : Y ⟂ᵢ[μ] Z)
    (hYZ_ae : Y =ᵐ[μ] Z) :
    ∃ c : E, μ.map Y = Measure.dirac c := by
  let ν : Measure E := μ.map Y
  have hν_prob : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hYZ_ident.aemeasurable_fst
  have hν_univ : ν Set.univ = 1 := hν_prob.measure_univ
  have hZeroOne : ∀ s : Set E, MeasurableSet s → ν s = 0 ∨ ν s = 1 := by
    intro s hs
    have hY_map : μ (Y ⁻¹' s) = ν s := by
      simp [ν, Measure.map_apply_of_aemeasurable hYZ_ident.aemeasurable_fst hs]
    have h_inter :
        μ (Y ⁻¹' s ∩ Z ⁻¹' s) = μ (Y ⁻¹' s) := by
      -- Proof comment: the almost-sure equality identifies the two membership events.
      refine measure_congr ?_
      filter_upwards [hYZ_ae] with ω hω
      apply propext
      constructor
      · intro h
        exact h.1
      · intro h
        change Y ω ∈ s at h
        refine ⟨h, ?_⟩
        simpa [hω] using h
    have h_sq : ν s = ν s * ν s := by
      -- Proof comment: independence factors the intersection event, while identical laws replace
      -- the `Z` marginal by the `Y` marginal.
      calc
        ν s = μ (Y ⁻¹' s) := hY_map.symm
        _ = μ (Y ⁻¹' s ∩ Z ⁻¹' s) := h_inter.symm
        _ = μ (Y ⁻¹' s) * μ (Z ⁻¹' s) :=
          hYZ_indep.measure_inter_preimage_eq_mul s s hs hs
        _ = μ (Y ⁻¹' s) * μ (Y ⁻¹' s) := by rw [← hYZ_ident.measure_mem_eq hs]
        _ = ν s * ν s := by rw [hY_map]
    have h_sq_real : (ν s).toReal = (ν s).toReal * (ν s).toReal := by
      simpa using congrArg ENNReal.toReal h_sq
    have h_factor : (ν s).toReal * ((ν s).toReal - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp h_factor with h_zero | h_one
    · left
      have hs_zero_or_top := (ENNReal.toReal_eq_zero_iff (ν s)).mp h_zero
      rcases hs_zero_or_top with hs_zero | hs_top
      · exact hs_zero
      · exact False.elim (measure_ne_top_of_subset (Set.subset_univ s)
          (by rw [hν_univ]; exact ENNReal.one_ne_top) hs_top)
    · right
      have h_toReal_one : (ν s).toReal = 1 := by
        linarith
      exact (ENNReal.toReal_eq_one_iff (ν s)).mp h_toReal_one
  have hsupport_subsingleton : ν.support.Subsingleton := by
    intro x hx y hy
    by_contra hxy
    let r : ℝ := dist x y / 2
    have hr : 0 < r := by
      dsimp [r]
      have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
      linarith
    have hx_ball_pos : 0 < ν (Metric.ball x r) := by
      -- Proof comment: every support point assigns positive mass to each of its open balls.
      exact (Measure.mem_support_iff_forall (μ := ν) x).mp hx _ (Metric.ball_mem_nhds x hr)
    have hy_ball_pos : 0 < ν (Metric.ball y r) := by
      exact (Measure.mem_support_iff_forall (μ := ν) y).mp hy _ (Metric.ball_mem_nhds y hr)
    have hx_ball_one : ν (Metric.ball x r) = 1 := by
      rcases hZeroOne (Metric.ball x r) measurableSet_ball with hx_zero | hx_one
      · exact (hx_ball_pos.ne' hx_zero).elim
      · exact hx_one
    have hx_ball_compl_zero : ν (Metric.ball x r)ᶜ = 0 := by
      exact
        (@prob_compl_eq_zero_iff _ _ ν _ hν_prob measurableSet_ball).2 hx_ball_one
    have hdisj : Disjoint (Metric.ball x r) (Metric.ball y r) := by
      refine Metric.ball_disjoint_ball ?_
      dsimp [r]
      nlinarith
    have hy_ball_zero : ν (Metric.ball y r) = 0 := by
      exact measure_mono_null hdisj.symm.subset_compl_right hx_ball_compl_zero
    exact (hy_ball_pos.ne' hy_ball_zero).elim
  have hν_ne_zero : ν ≠ 0 := @IsProbabilityMeasure.ne_zero _ _ ν hν_prob
  obtain ⟨c, hc⟩ : ν.support.Nonempty := Measure.nonempty_support hν_ne_zero
  have hsupport_eq : ν.support = ({c} : Set E) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_singleton_iff.mpr (hsupport_subsingleton hx hc)
    · intro hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hc
  refine ⟨c, Measure.ext fun s hs ↦ ?_⟩
  have hsingleton_compl_zero : ν ({c} : Set E)ᶜ = 0 := by
    -- Proof comment: a probability measure is concentrated on its support, which is `{c}` here.
    simpa [hsupport_eq] using (Measure.measure_compl_support : ν ν.supportᶜ = 0)
  by_cases hc_mem : c ∈ s
  · have hs_compl_zero : ν sᶜ = 0 := by
      refine measure_mono_null ?_ hsingleton_compl_zero
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hxc
      exact hx (hxc ▸ hc_mem)
    have hs_one : ν s = 1 := (@prob_compl_eq_zero_iff _ _ ν s hν_prob hs).mp hs_compl_zero
    simpa [ν, Measure.dirac_apply' c hs, hc_mem] using hs_one
  · have hs_zero : ν s = 0 := by
      refine measure_mono_null ?_ hsingleton_compl_zero
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hxc
      exact hc_mem (hxc ▸ hx)
    simpa [ν, Measure.dirac_apply' c hs, hc_mem] using hs_zero
