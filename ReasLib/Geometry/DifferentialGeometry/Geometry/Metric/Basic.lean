/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]

/-- A finite-dimensional real model space is complete. -/
protected theorem completeSpace_of_finiteDimensional_real [FiniteDimensional ℝ E] :
    CompleteSpace E :=
  FiniteDimensional.complete ℝ E

/-- The smoothness order is unchanged by the successor in the tangent bundle construction. -/
protected theorem isManifold_infty_add_one_of_smooth
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [h : IsManifold I ∞ M] : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  h

abbrev SmoothRiemannianMetric
    (I : ModelWithCorners Real E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M -> Type _)

@[ext]
theorem SmoothRiemannianMetric.ext_inner
    {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g h : SmoothRiemannianMetric I M}
    (hinner : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner x v w) :
    g = h := by
  obtain ⟨gi, gs, gp, gb, gc⟩ := g
  obtain ⟨hi, hs, hp, hb, hc⟩ := h
  have hfield : gi = hi :=
    funext fun x =>
      ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun w => hinner x v w
  subst hfield
  rfl

theorem SmoothRiemannianMetric.inner_congr_of_base_eq
    {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {a b : M}
    {v w : TangentSpace I a} {v' w' : TangentSpace I b}
    (hab : a = b) (hv : v = v') (hw : w = w') :
    g.inner a v w = g.inner b v' w' := by
  subst hab
  rw [hv, hw]

theorem SmoothRiemannianMetric.linearIndependent_of_orthonormal
    {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {x : M} (frame : ι → TangentSpace I x)
    (horth : ∀ i j, g.inner x (frame i) (frame j) = if i = j then 1 else 0) :
    LinearIndependent ℝ frame := by
  apply LinearMap.linearIndependent_of_isOrthoᵢ (B := (g.inner x).toLinearMap₁₂)
  · rw [LinearMap.isOrthoᵢ_def]
    intro i j hij
    exact (horth i j).trans (ite_eq_right hij)
  · intro i
    change g.inner x (frame i) (frame i) ≠ 0
    rw [horth i i, ite_eq_left rfl]
    exact one_ne_zero

theorem metric_inner_self_nonneg
    {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le

end DifferentialGeometry
