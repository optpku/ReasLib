/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.ProjectionInequalities
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DifferentialGeometry.Analysis.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def normalCone (C : Set E) (p : E) : Set E :=
  {ν | p ∈ C ∧ ∀ q ∈ C, inner ℝ ν (q - p) ≤ 0}

theorem mem_normalCone {C : Set E} {p ν : E} :
    ν ∈ normalCone C p ↔ p ∈ C ∧ ∀ q ∈ C, inner ℝ ν (q - p) ≤ 0 := Iff.rfl

@[simp] theorem zero_mem_normalCone {C : Set E} {p : E} :
    (0 : E) ∈ normalCone C p ↔ p ∈ C := by
  simp [normalCone]

theorem smul_mem_normalCone {C : Set E} {p ν : E} {a : ℝ}
    (ha : 0 ≤ a) (hν : ν ∈ normalCone C p) : a • ν ∈ normalCone C p := by
  refine ⟨hν.1, fun q hq => ?_⟩
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ha (hν.2 q hq)

theorem add_mem_normalCone {C : Set E} {p ν μ : E}
    (hν : ν ∈ normalCone C p) (hμ : μ ∈ normalCone C p) :
    ν + μ ∈ normalCone C p := by
  refine ⟨hν.1, fun q hq => ?_⟩
  rw [inner_add_left]
  exact add_nonpos (hν.2 q hq) (hμ.2 q hq)

theorem convex_normalCone (C : Set E) (p : E) : Convex ℝ (normalCone C p) := by
  intro ν hν μ hμ a b ha hb _
  exact add_mem_normalCone (smul_mem_normalCone ha hν) (smul_mem_normalCone hb hμ)

theorem isClosed_normalCone (C : Set E) (p : E) : IsClosed (normalCone C p) := by
  by_cases hp : p ∈ C
  · simp only [normalCone, hp, true_and]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · simp [normalCone, hp]

theorem sub_mem_normalCone_iff {C : Set E} (hC : Convex ℝ C) {z p : E} (hp : p ∈ C) :
    z - p ∈ normalCone C p ↔ ‖z - p‖ = Metric.infDist z C := by
  simp only [mem_normalCone, hp, true_and]
  exact (InnerProductSpace.norm_sub_eq_infDist_iff_inner_nonpos hC hp).symm

theorem eq_of_sub_mem_normalCone {C : Set E} {z p q : E}
    (hp : z - p ∈ normalCone C p) (hq : z - q ∈ normalCone C q) : p = q :=
  InnerProductSpace.eq_of_projection_inequalities (hp.2 q hq.1) (hq.2 p hp.1)

theorem existsUnique_norm_sub_eq_infDist {C : Set E}
    (hne : C.Nonempty) (hcomplete : IsComplete C) (hconvex : Convex ℝ C) (z : E) :
    ∃! p, p ∈ C ∧ ‖z - p‖ = Metric.infDist z C :=
  InnerProductSpace.existsUnique_nearestPoint hne hcomplete hconvex z

theorem inner_sub_le_infDist_of_mem_normalCone {C : Set E} {p ν : E}
    (hν : ν ∈ normalCone C p) (hνnorm : ‖ν‖ ≤ 1) (y : E) :
    inner ℝ ν (y - p) ≤ Metric.infDist y C := by
  apply (Metric.le_infDist ⟨p, hν.1⟩).mpr
  intro q hq
  have hnormal := hν.2 q hq
  have hinner := real_inner_le_norm ν (y - q)
  have hnorm := mul_le_of_le_one_left (norm_nonneg (y - q)) hνnorm
  rw [dist_eq_norm]
  rw [inner_sub_right] at hnormal hinner ⊢
  linarith

theorem exists_unit_mem_normalCone_of_notMem {C : Set E}
    (hne : C.Nonempty) (hcomplete : IsComplete C) (hconvex : Convex ℝ C)
    {z : E} (hz : z ∉ C) :
    ∃ p ∈ C, ‖z - p‖ = Metric.infDist z C ∧
      ‖‖z - p‖⁻¹ • (z - p)‖ = 1 ∧ ‖z - p‖⁻¹ • (z - p) ∈ normalCone C p ∧
      ∀ y : E, inner ℝ (‖z - p‖⁻¹ • (z - p)) (y - p) ≤ Metric.infDist y C := by
  obtain ⟨p, ⟨hp, hmin⟩, _⟩ := existsUnique_norm_sub_eq_infDist hne hcomplete hconvex z
  have hne : z - p ≠ 0 := fun h => hz (sub_eq_zero.mp h ▸ hp)
  have hnorm : ‖‖z - p‖⁻¹ • (z - p)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hnormal : ‖z - p‖⁻¹ • (z - p) ∈ normalCone C p :=
    smul_mem_normalCone (inv_nonneg.mpr (norm_nonneg _))
      ((sub_mem_normalCone_iff hconvex hp).mpr hmin)
  exact ⟨p, hp, hmin, hnorm, hnormal,
    inner_sub_le_infDist_of_mem_normalCone hnormal hnorm.le⟩

/-- At positive distance, the unit normal at a nearest point attains the
distance bound. The radius can be supplied by a contact condition. -/
theorem exists_unit_normal_of_infDist_eq {C : Set E} (hne : C.Nonempty)
    (hc : IsComplete C) (hC : Convex ℝ C) {z : E} {r : ℝ}
    (hr : 0 < r) (h : Metric.infDist z C = r) :
    ∃ p ∈ C, ‖z - p‖ = r ∧ ‖r⁻¹ • (z - p)‖ = 1 ∧
      r⁻¹ • (z - p) ∈ normalCone C p ∧
      inner ℝ (r⁻¹ • (z - p)) (z - p) = Metric.infDist z C := by
  have hz : z ∉ C := fun hz ↦ hr.ne' (h.symm.trans (Metric.infDist_zero_of_mem hz))
  obtain ⟨p, hp, hmin, hunit, hn, _⟩ := exists_unit_mem_normalCone_of_notMem hne hc hC hz
  have he := hmin.trans h
  rw [he] at hunit hn
  refine ⟨p, hp, he, hunit, hn, ?_⟩
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, h, pow_two,
    ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

end DifferentialGeometry.Analysis.Convex
