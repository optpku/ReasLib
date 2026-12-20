/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Campanato
import ReasLib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_campanato_bound_of_mean_square_decay
    {Ω : Set E} {u : E → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius,
        (u x - ⨍ y in Metric.ball b.center b.radius, u y) ^ 2) ≤
        C * b.radius ^ (2 + 2 * α)) :
    ∃ Ccamp : ℝ, 0 ≤ Ccamp ∧ DeGiorgi.HasCampanatoBound u x₀ R α Ccamp := by
  exact ⟨_, Real.sqrt_nonneg _,
    Sobolev.Euclidean.campanato_bound_of_mean_square_decay hu hball hC henergy⟩

end DifferentialGeometry.Analysis

end

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Use the full excess in the Hilbert direct sum of all target spaces.
The same constant applies to every projection. -/
@[deprecated_arg hα1 _hα1 (since := "2026-12-15")]
theorem exists_holder_representative_of_gradient_excess_bound
    {ι : Type*} [Fintype ι] {G : ι → V → V} {x₀ : V} {R α K : ℝ}
    (hR : 0 < R) (hα : 0 < α) (_hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict (Metric.ball x₀ R)))
    (hexcess : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∑ i, ∫ x in Metric.ball b.center b.radius,
        ‖G i x - ⨍ y in Metric.ball b.center b.radius, G i y‖ ^ 2) ≤
          K * b.radius ^ (2 + 2 * α)) :
    ∃ (g : ι → V → V) (C : ι → ℝ),
      (∀ i, 0 ≤ C i) ∧
      (∀ i, g i =ᵐ[volume.restrict (Metric.ball x₀ R)] G i) ∧
      (∀ i, ContinuousOn (g i) (Metric.ball x₀ (R / 2))) ∧
      ∀ i, ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        ‖g i x - g i y‖ ≤ C i * ‖x - y‖ ^ α := by
  let U : V → PiLp 2 (fun _ : ι => V) := fun x => WithLp.toLp 2 fun i => G i x
  have hm : MemLp U 2 (volume.restrict (Metric.ball x₀ R)) := MemLp.of_eval_piLp hG
  have h : IsCampanatoOn volume U x₀ R 2 α K := by
    refine IsCampanatoOn.of_integral_sq hm Subset.rfl ?_
    intro x r hr hrR hs
    let b : DeGiorgi.CampanatoBall x₀ R := ⟨(x, r), hr, hrR, hs⟩
    let _ : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    rw [(hm.mono_measure (Measure.restrict_mono_set volume hs)).integral_norm_sub_average_sq_piLp]
    simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using! hexcess b
  obtain ⟨v, hv, hbound⟩ := h.exists_holder_representative (by norm_num) hK hα hR
  let H := 2 * campanatoFactor (volume : Measure V) 2 K * ((1 - 2 ^ (-α))⁻¹ + 2 ^ α)
  have hH : 0 ≤ H := IsCampanatoOn.holder_constant_nonneg hK volume 2 hα
  have hproj (i : ι) (x) (hx : x ∈ Metric.ball x₀ (R / 2))
      (y) (hy : y ∈ Metric.ball x₀ (R / 2)) :
      ‖v x i - v y i‖ ≤ H * ‖x - y‖ ^ α :=
    (PiLp.norm_apply_le (v x - v y) i).trans (hbound x hx y hy)
  refine ⟨fun i x => v x i, fun _ => H, fun _ => hH, ?_,
    fun i => ContinuousOn.of_dist_le_rpow hH hα (fun x hx y hy => by
      simpa only [dist_eq_norm] using (hproj i) x hx y hy), hproj⟩
  intro i
  filter_upwards [hv] with x hx
  rw [hx]

variable {ι : Type*} [Fintype ι]
local notation "F" => EuclideanSpace ℝ ι

@[deprecated_arg hα1 _hα1 (since := "2026-12-15")]
theorem exists_holder_bound_of_continuous_weak_gradient_power_bound
    {z : V → F} {x₀ : V} {R α K : ℝ} (hR : 0 < R) (hα : 0 < α) (_hα1 : α ≤ 1)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball x₀ R))
    (hzc : ContinuousOn z (Metric.ball x₀ R)) (hK : 0 ≤ K)
    (hpower : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∑ i : ι, ∫ x in Metric.ball b.center b.radius, ‖(hz i).weakGrad x‖ ^ 2) ≤
        K * b.radius ^ (2 * α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
      ‖z x - z y‖ ≤ C * ‖x - y‖ ^ α := by
  have h := isCampanatoOn_of_vector_gradient_energy (C := K) (α := α) hz Subset.rfl
    (by simpa using hpower)
  rw [DeGiorgi.CPoincVal_two] at h
  have h4 : 0 ≤ 4 * K := by positivity
  refine ⟨_, IsCampanatoOn.holder_constant_nonneg h4 (volume : Measure V) 2 hα, fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm] using h.dist_le_of_continuousOn (by norm_num) h4 hα hR hzc hx hy

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
