/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.LeastArea
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Comparison

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {D : RealTimeInterval} {a b : ℝ}

theorem RicciBackground.inner_le_exp_mul_inner
    (B : RicciBackground (I := I) (M := M) D a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (p : M) (v : TangentSpace I p) :
    (B.family.metric s).inner p v v ≤
      Real.exp (2 * B.B₀ * |s - t|) * (B.family.metric t).inner p v v := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply DifferentialGeometry.inner_le_exp_mul_inner_of_abs_deriv_le B.family.metric p v ?_ hs ht
  intro r hr
  refine ⟨-2 * B.family.ricciAt r p (vec2 v v), ?_, ?_⟩
  · have h := metric_derivWithin_eq_neg_two_ricci
      (show SolutionOn (I := I) (M := M) D from ⟨B.family⟩) B.equation
      ⟨r, B.regular hr⟩ p v v
    exact h.mono (fun u hu => D.regular_subset (B.regular hu))
  · have habs := abs_apply_le_norm0S (B.family.metric r) p 2
      (B.family.ricciAt r p) (vec2 v v)
    have hprod : (∏ i : Fin 2, Real.sqrt ((B.family.metric r).inner p
        ((vec2 v v) i) ((vec2 v v) i))) = (B.family.metric r).inner p v v := by
      rw [Fin.prod_univ_two]
      simp only [vec2, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact Real.mul_self_sqrt (DifferentialGeometry.metric_inner_self_nonneg
        (B.family.metric r) p v)
    rw [hprod] at habs
    have hnorm : Real.sqrt (normSq0S (B.family.metric r) p 2 (B.family.ricciAt r p)) ≤ B.B₀ :=
      Real.sqrt_le_iff.mpr ⟨B.B₀_nonneg, B.ricci_bound r hr p⟩
    have hb := habs.trans (mul_le_mul_of_nonneg_right hnorm
      (DifferentialGeometry.metric_inner_self_nonneg (B.family.metric r) p v))
    rw [abs_mul, abs_neg, abs_two]
    nlinarith

end

section

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem RicciBackground.leastArea_le_exp_mul_leastArea
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (γ : DifferentialGeometry.Topology.freeLoop M) :
    Geometry.leastSpanningArea (B.family.metric t) γ ≤
      Real.exp (2 * B.B₀ * |t - s|) *
        Geometry.leastSpanningArea (B.family.metric s) γ := by
  let A := Real.exp (2 * B.B₀ * |t - s|)
  have hA : 0 < A := Real.exp_pos _
  have hlo (q : M) (v : TangentSpace I q) :
      A⁻¹ * (B.family.metric s).inner q v v ≤ (B.family.metric t).inner q v v := by
    apply (inv_mul_le_iff₀ hA).mpr
    simpa only [A, abs_sub_comm s t] using B.inner_le_exp_mul_inner hs ht q v
  exact (Geometry.leastSpanningArea_metric_bounds (B.family.metric s) (B.family.metric t)
    (inv_pos.mpr hA) hA hlo (B.inner_le_exp_mul_inner ht hs) γ).2

theorem RicciBackground.leastArea_le_exp_mul_leastArea_of_le
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (γ : DifferentialGeometry.Topology.freeLoop M) :
    Geometry.leastSpanningArea (B.family.metric t) γ ≤
      Real.exp (2 * B.B₀ * (t - s)) *
        Geometry.leastSpanningArea (B.family.metric s) γ := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
    B.leastArea_le_exp_mul_leastArea hs ht γ

end

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
