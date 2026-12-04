/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointSet
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel

/-!
# Distance to the limiting circle of a two-phase DFP orbit

For a circle of positive radius `G` centered at `C`, the distance of
`x` to the circle is `|‖x - C‖ - G|`. Any representative `C + G • u`
with unit vector `u` also gives an upper bound. Consequently a little-o
vector remainder relative to such representatives gives a little-o
distance bound at the same scale, and the distance tends to zero when
the comparison scale tends to zero.
-/

public section

open Filter
open scoped Asymptotics Topology

namespace DFP.TwoPhaseOrbit

/-- The distance to an affine unit-sphere limiting circle is its absolute radial deviation. -/
theorem infDist_limitCircle (C : EuclideanSpace ℝ (Fin 2)) (G : ℝ) (hG : 0 < G)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x (limitCircle C G) = |‖x - C‖ - G| := by
  rw [limitCircle_eq_sphere C G hG]
  simpa [dist_eq_norm] using Metric.infDist_sphere x C G hG.le

/-- The distance to the limiting circle is bounded by the norm of the displacement from
the affine representative determined by any unit vector. -/
theorem infDist_limitCircle_le_norm_sub_smul
    (C : EuclideanSpace ℝ (Fin 2)) (G : ℝ)
    (x u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    Metric.infDist x (limitCircle C G) ≤ ‖x - C - G • u‖ := by
  have hmem : C + G • u ∈ limitCircle C G := by
    exact mem_limitCircle.mpr ⟨u, hu, rfl⟩
  have hdist := Metric.infDist_le_dist_of_mem (x := x) hmem
  have hdiff : x - (C + G • u) = x - C - G • u := by
    abel
  rw [dist_eq_norm, hdiff] at hdist
  exact hdist

/-- When the frame vectors are eventually unit, a little-o vector remainder gives a
little-o bound at the same scale for the distance to the limiting circle. -/
theorem isLittleO_infDist_limitCircle
    {ι : Type*} {l : Filter ι}
    {x direction : ι → EuclideanSpace ℝ (Fin 2)}
    {C : EuclideanSpace ℝ (Fin 2)} {G : ℝ} {scale : ι → ℝ}
    (hunit : ∀ᶠ i in l, ‖direction i‖ = 1)
    (hrem :
      (fun i ↦ x i - C - G • direction i) =o[l] scale) :
    (fun i ↦ Metric.infDist (x i) (limitCircle C G)) =o[l] scale := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [hunit, hrem.bound hc] with i hi hremi
  have hdist := infDist_limitCircle_le_norm_sub_smul
    C G (x i) (direction i) hi
  calc
    ‖Metric.infDist (x i) (limitCircle C G)‖ =
        Metric.infDist (x i) (limitCircle C G) := by
          rw [Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    _ ≤ ‖x i - C - G • direction i‖ := hdist
    _ ≤ c * ‖scale i‖ := hremi

/-- The distance to the limiting circle tends to zero if the frame vectors are eventually
unit, the vector remainder is little-o of the comparison scale, and that scale tends to zero. -/
theorem tendsto_infDist_limitCircle_zero
    {ι : Type*} {l : Filter ι}
    {x direction : ι → EuclideanSpace ℝ (Fin 2)}
    {C : EuclideanSpace ℝ (Fin 2)} {G : ℝ} {scale : ι → ℝ}
    (hunit : ∀ᶠ i in l, ‖direction i‖ = 1)
    (hrem :
      (fun i ↦ x i - C - G • direction i) =o[l] scale)
    (hscale : Tendsto scale l (𝓝 0)) :
    Tendsto (fun i ↦ Metric.infDist (x i) (limitCircle C G)) l (𝓝 0) := by
  exact (isLittleO_infDist_limitCircle hunit hrem).tendsto_zero_of_tendsto
    hscale

end DFP.TwoPhaseOrbit
