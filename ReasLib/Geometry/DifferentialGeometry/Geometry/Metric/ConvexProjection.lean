/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section

open scoped InnerProductSpace NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Set E} (hne : s.Nonempty) (hs : IsComplete s) (hc : Convex ℝ s)

def convexProjection (x : E) : s :=
  ⟨(exists_norm_eq_iInf_of_complete_convex hne hs hc x).choose,
    (exists_norm_eq_iInf_of_complete_convex hne hs hc x).choose_spec.1⟩

theorem convexProjection_variational (x : E) (y : s) :
    ⟪x - convexProjection hne hs hc x, (y : E) - convexProjection hne hs hc x⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hc (convexProjection hne hs hc x).property).mp
    (exists_norm_eq_iInf_of_complete_convex hne hs hc x).choose_spec.2 y y.property

/-- The variational inequality characterizes the nearest point. -/
theorem convexProjection_eq_of_variational (x : E) (p : s)
    (hp : ∀ y : s, ⟪x - (p : E), (y : E) - p⟫_ℝ ≤ 0) :
    convexProjection hne hs hc x = p := by
  let q := convexProjection hne hs hc x
  have hq : ⟪x - (q : E), (p : E) - q⟫_ℝ ≤ 0 :=
    convexProjection_variational hne hs hc x p
  rw [← neg_sub (q : E) (p : E), inner_neg_right, neg_nonpos] at hq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply real_inner_self_nonpos.mp
  change ⟪(q : E) - p, (q : E) - p⟫_ℝ ≤ 0
  calc
    _ = ⟪(x - (p : E)) - (x - (q : E)), (q : E) - p⟫_ℝ := by
      rw [sub_sub_sub_cancel_left]
    _ ≤ 0 := by rw [inner_sub_left]; exact sub_nonpos.mpr ((hp q).trans hq)

/-- Orthogonal changes of coordinates commute with nearest-point projection. -/
theorem convexProjection_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {t : Set F} (hne' : t.Nonempty) (ht : IsComplete t) (htc : Convex ℝ t)
    (e : E ≃ₗᵢ[ℝ] F) (he : ∀ y, e y ∈ t ↔ y ∈ s) (x : E) :
    convexProjection hne' ht htc (e x) =
      ⟨e (convexProjection hne hs hc x), (he _).mpr (Subtype.property _)⟩ := by
  apply convexProjection_eq_of_variational
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [← map_sub, e.inner_map_map]
  exact convexProjection_variational hne hs hc x ⟨z, (he z).mp hy⟩

@[simp] theorem convexProjection_of_mem (x : s) : convexProjection hne hs hc x = x := by
  apply Subtype.ext
  exact (sub_eq_zero.mp (real_inner_self_nonpos.mp (convexProjection_variational hne hs hc x x))).symm

theorem convexProjection_lipschitz : LipschitzWith 1 (convexProjection hne hs hc) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p : E := convexProjection hne hs hc x
  let q : E := convexProjection hne hs hc y
  let d : E := p - q
  have hx : 0 ≤ ⟪x - p, d⟫_ℝ := by
    have h := convexProjection_variational hne hs hc x (convexProjection hne hs hc y)
    change ⟪x - p, q - p⟫_ℝ ≤ 0 at h
    rw [show q - p = -d by dsimp [d]; abel, inner_neg_right] at h
    linarith
  have hy : ⟪y - q, d⟫_ℝ ≤ 0 :=
    convexProjection_variational hne hs hc y (convexProjection hne hs hc x)
  have hi : ⟪x - y, d⟫_ℝ = ‖d‖ ^ 2 + ⟪x - p, d⟫_ℝ - ⟪y - q, d⟫_ℝ := by
    rw [show x - y = d + (x - p) - (y - q) by dsimp [d]; abel,
      inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
  have hC := real_inner_le_norm (x - y) d
  have hmul : ‖d‖ * ‖d‖ ≤ ‖x - y‖ * ‖d‖ := by nlinarith
  change dist p q ≤ (1 : ℝ≥0) * dist x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  change ‖d‖ ≤ ‖x - y‖
  rcases (norm_nonneg d).eq_or_lt with hd | hd
  · rw [← hd]
    exact norm_nonneg _
  · exact (mul_le_mul_iff_of_pos_right hd).mp hmul

end DifferentialGeometry.Geometry
