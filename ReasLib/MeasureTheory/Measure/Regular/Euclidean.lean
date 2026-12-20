/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Regular measures on Euclidean space

Lebesgue volume on every finite-dimensional real Euclidean space is regular
and Radon. In positive dimension, the pushforward of counting measure along the
sequence with coordinate `1 / (n + 1)` on a fixed axis gives a σ-finite measure
that fails outer regularity. The origin has measure zero, but every open
neighborhood of it has infinite measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 13.
-/

open MeasureTheory

namespace EuclideanSpace

variable {d : ℕ}

/-- Lebesgue volume on real Euclidean space of any finite dimension is a regular measure. -/
public theorem isRegularMeasure_volume (d : ℕ) :
    IsRegularMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  IsRegularMeasure.of_owner volume

/-- Lebesgue volume on real Euclidean space of any finite dimension is a Radon measure. -/
public theorem isRadonMeasure_volume (d : ℕ) :
    IsRadonMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  IsRadonMeasure.of_owner volume

/-- The points with coordinate `1 / (n + 1)` on the `i0`-axis accumulate at `0`. -/
private noncomputable def axisReciprocalPoint (i0 : Fin d) : ℕ → EuclideanSpace ℝ (Fin d) :=
  fun n ↦ EuclideanSpace.single i0 (1 / (n + 1 : ℝ))

/-- The reciprocal sequence on a coordinate axis is a measurable embedding. -/
private lemma axisReciprocalPoint_measurableEmbedding (i0 : Fin d) :
    MeasurableEmbedding (axisReciprocalPoint (d := d) i0) := by
  -- Reading the distinguished coordinate reduces equality to equality of reciprocals.
  refine (measurable_of_countable _).measurableEmbedding ?_
  intro m n hmn
  have hcoord :=
    congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i0) hmn
  have hdiv :
      (1 / (m + 1 : ℝ)) = 1 / (n + 1 : ℝ) := by
    simpa [axisReciprocalPoint] using hcoord
  have hsucc : m + 1 = n + 1 := by
    exact_mod_cast eq_of_one_div_eq_one_div hdiv
  exact Nat.succ.inj hsucc

/-- The reciprocal sequence on a coordinate axis never hits `0`. -/
private lemma axisReciprocalPoint_preimage_zero (i0 : Fin d) :
    axisReciprocalPoint (d := d) i0 ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
  -- Every support point has a nonzero `i0`-coordinate, so the singleton fiber at `0` is empty.
  ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro hn
  have hcoord :=
    congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i0) hn
  have hdiv : (1 / (n + 1 : ℝ)) = 0 := by
    simpa [axisReciprocalPoint] using hcoord
  exact one_div_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0) hdiv

/-- Every open neighborhood of `0` contains infinitely many points of the reciprocal
sequence on a coordinate axis. -/
private lemma axisReciprocalPoint_preimage_infinite_of_isOpen (i0 : Fin d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U) :
    (axisReciprocalPoint (d := d) i0 ⁻¹' U).Infinite := by
  -- Openness at `0` gives a small ball inside `U`.
  rcases Metric.mem_nhds_iff.1 (hU.mem_nhds h0U) with ⟨ε, hεpos, hεU⟩
  rcases exists_nat_one_div_lt hεpos with ⟨N, hNε⟩
  have htail :
      Set.Ici N ⊆ axisReciprocalPoint (d := d) i0 ⁻¹' U := by
    intro n hn
    have hdiv_le : (1 / (n + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) := by
      have hsucc : N + 1 ≤ n + 1 := Nat.succ_le_succ hn
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hsucc)
    have hdiv_nonneg : 0 ≤ 1 / (n + 1 : ℝ) := by
      exact le_of_lt (Nat.one_div_pos_of_nat : 0 < 1 / (n + 1 : ℝ))
    have hnorm_lt : ‖axisReciprocalPoint (d := d) i0 n‖ < ε := by
      calc
        ‖axisReciprocalPoint (d := d) i0 n‖ = ‖1 / (n + 1 : ℝ)‖ := by
          simp [axisReciprocalPoint]
        _ = 1 / (n + 1 : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hdiv_nonneg]
        _ ≤ 1 / (N + 1 : ℝ) := hdiv_le
        _ < ε := hNε
    have hmemBall : axisReciprocalPoint (d := d) i0 n ∈ Metric.ball 0 ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt
    exact hεU hmemBall
  -- A whole infinite tail lies in the preimage, so the preimage is infinite.
  exact Set.Infinite.mono htail (Set.Ici_infinite N)

/-- In positive dimension, real Euclidean space admits a σ-finite measure that fails regularity.
Counting measure on a reciprocal sequence along a coordinate axis has zero mass at the origin
and infinite mass on every open neighborhood of it. -/
public theorem exists_sigmaFinite_not_isRegularMeasure (d : ℕ) (hd : 0 < d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      SigmaFinite μ ∧ ¬ IsRegularMeasure μ := by
  let i0 : Fin d := ⟨0, hd⟩
  let f : ℕ → EuclideanSpace ℝ (Fin d) := axisReciprocalPoint (d := d) i0
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (Measure.count : Measure ℕ).map f
  let A : Set (EuclideanSpace ℝ (Fin d)) := {0}
  have hf : MeasurableEmbedding f := axisReciprocalPoint_measurableEmbedding (d := d) i0
  have hσ : SigmaFinite μ := by
    -- A measurable embedding preserves `σ`-finiteness under pushforward.
    have hmap : SigmaFinite ((Measure.count : Measure ℕ).map f) := hf.sigmaFinite_map
    simpa [μ] using hmap
  have hzero : μ A = 0 := by
    -- The singleton `{0}` has empty preimage under the support map.
    calc
      μ A = (Measure.count : Measure ℕ) (f ⁻¹' A) :=
        hf.map_apply Measure.count A
      _ = (Measure.count : Measure ℕ) ∅ := by
        change Measure.count (axisReciprocalPoint i0 ⁻¹' ({0} : Set _)) = _
        rw [axisReciprocalPoint_preimage_zero]
      _ = 0 := measure_empty
  have hopen_top {U : Set (EuclideanSpace ℝ (Fin d))}
      (hU : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U) : μ U = ⊤ := by
    have hpre :
        (f ⁻¹' U).Infinite := by
      simpa [f] using
        axisReciprocalPoint_preimage_infinite_of_isOpen (d := d) i0 hU h0U
    -- Any neighborhood of `0` contains infinitely many atoms, so its mass is infinite.
    calc
      μ U = (Measure.count : Measure ℕ) (f ⁻¹' U) :=
        hf.map_apply Measure.count U
      _ = ⊤ := Measure.count_apply_eq_top.2 hpre
  refine ⟨μ, hσ, ?_⟩
  intro hreg
  have houter : Measure.OuterRegular μ := IsRegularMeasure.outerRegular hreg
  have hzero_lt_one : μ A < 1 := by
    rw [hzero]
    simp
  -- Outer regularity would provide a small open neighborhood of `{0}`.
  have hA : MeasurableSet A := measurableSet_singleton 0
  have hOpenWitness : ∃ U, U ⊇ A ∧ IsOpen U ∧ μ U < 1 :=
    @Measure.OuterRegular.outerRegular _ _ _ μ houter A hA 1 hzero_lt_one
  rcases hOpenWitness with ⟨U, hUzero, hUopen, hUone⟩
  have h0A : (0 : EuclideanSpace ℝ (Fin d)) ∈ A := by
    simp [A]
  have h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := hUzero h0A
  have hUtop : μ U = ⊤ := hopen_top hUopen h0U
  rw [hUtop] at hUone
  simp at hUone

end EuclideanSpace
