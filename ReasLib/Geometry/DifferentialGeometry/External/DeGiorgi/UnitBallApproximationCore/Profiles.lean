/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Analysis.Calculus.RadialCutoff
import ReasLib.Analysis.SpecialFunctions.SmoothTransitionBounds
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.PositivePartPrelude
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Chapter 02: Unit-Ball Approximation Profiles

This module contains the smooth cutoff profiles and the basic compact-support
approximation tool used in the unit-ball argument.
-/

noncomputable section

open MeasureTheory Topology Set Function
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Sharp derivative bound for the smooth cutoff profiles. -/
noncomputable def Mst : ℝ≥0 := 2

open Real in
lemma smoothTransition_nnnorm_deriv_le :
    ∀ x : ℝ, ‖deriv smoothTransition x‖₊ ≤ Mst :=
  fun x => NNReal.coe_le_coe.mp (by
    simpa [Mst] using Real.smoothTransition.abs_deriv_le_two x)

open Real in
lemma smoothTransition_lipschitz : LipschitzWith Mst Real.smoothTransition :=
  Real.smoothTransition.lipschitzWith

def myCutoff (x₀ : E) (r R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((R - ‖x - x₀‖) / (R - r))

omit [NeZero d] in
lemma myCutoff_nonneg (x₀ : E) (r R : ℝ) (x : E) : 0 ≤ myCutoff x₀ r R x :=
  Real.smoothTransition.nonneg _

omit [NeZero d] in
lemma myCutoff_le_one (x₀ : E) (r R : ℝ) (x : E) : myCutoff x₀ r R x ≤ 1 :=
  Real.smoothTransition.le_one _

omit [NeZero d] in
lemma myCutoff_eq_one {x₀ : E} {r R : ℝ} (hrR : r < R) {x : E}
    (hx : x ∈ Metric.ball x₀ r) : myCutoff x₀ r R x = 1 := by
  unfold myCutoff
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_pos.2 hrR)]
  have : ‖x - x₀‖ < r := by rwa [← dist_eq_norm, ← Metric.mem_ball]
  linarith

omit [NeZero d] in
lemma myCutoff_eq_zero {x₀ : E} {r R : ℝ} (hrR : r < R) {x : E}
    (hx : x ∉ Metric.closedBall x₀ R) : myCutoff x₀ r R x = 0 := by
  unfold myCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hx' : R < dist x x₀ := by
    rw [Metric.mem_closedBall, not_le] at hx
    exact hx
  have hx'' : R < ‖x - x₀‖ := by
    simpa [dist_eq_norm] using hx'
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

omit [NeZero d] in
lemma myCutoff_support_subset (x₀ : E) {r R : ℝ} (hrR : r < R) :
    tsupport (myCutoff x₀ r R) ⊆ Metric.closedBall x₀ R := by
  apply closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  contrapose! hx
  simp only [mem_support, ne_eq, not_not]
  exact myCutoff_eq_zero hrR hx

omit [NeZero d] in
lemma myCutoff_contDiff {x₀ : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ (⊤ : ℕ∞) (myCutoff x₀ r R) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition ((R - t) / (R - r))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  refine hf.comp_norm_sub_of_constant x₀ hr (v := 1) fun t _ ht => ?_
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hrR)).mpr (by linarith))

omit [NeZero d] in
private lemma radial_lipschitz (x₀ : E) {r R : ℝ} (hrR : r < R) :
    LipschitzWith ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_pos.2 hrR).le⟩
      (fun x : E => (R - ‖x - x₀‖) / (R - r)) := by
  have hl : LipschitzWith ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_pos.mpr hrR).le⟩
      (fun t : ℝ => t / (R - r)) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change dist (a / (R - r)) (b / (R - r)) ≤ (R - r)⁻¹ * dist a b
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (sub_pos.mpr hrR), inv_mul_eq_div]
  exact hl.comp_const_sub_norm x₀ R

omit [NeZero d] in
lemma myCutoff_lipschitz (x₀ : E) {r R : ℝ} (hrR : r < R) :
    LipschitzWith (Mst * ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_pos.2 hrR).le⟩)
      (myCutoff x₀ r R) :=
  smoothTransition_lipschitz.comp (radial_lipschitz x₀ hrR)

omit [NeZero d] in
lemma myCutoff_fderiv_bound (x₀ : E) {r R : ℝ} (hrR : r < R) (x : E) :
    ‖fderiv ℝ (myCutoff x₀ r R) x‖ ≤ ↑Mst * (R - r)⁻¹ := by
  have h : ‖fderiv ℝ (myCutoff x₀ r R) x‖ ≤
      ↑(Mst * ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hrR.le)⟩) :=
    norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (myCutoff_lipschitz x₀ hrR)
  change ‖fderiv ℝ (myCutoff x₀ r R) x‖ ≤ (Mst : ℝ) * (R - r)⁻¹ at h
  exact h

structure Cutoff (x₀ : E) (r R : ℝ) where
  toFun : E → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  nonneg : ∀ x, 0 ≤ toFun x
  le_one : ∀ x, toFun x ≤ 1
  eq_one : ∀ x ∈ Metric.ball x₀ r, toFun x = 1
  support_subset : tsupport toFun ⊆ Metric.closedBall x₀ R
  grad_bound : ∀ x, ‖fderiv ℝ toFun x‖ ≤ ↑Mst * (R - r)⁻¹

omit [NeZero d] in
theorem Cutoff.exists (x₀ : E) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ _η : Cutoff x₀ r R, True :=
  ⟨⟨myCutoff x₀ r R,
    by simpa using (myCutoff_contDiff (x₀ := x₀) hr hR),
    myCutoff_nonneg x₀ r R,
    myCutoff_le_one x₀ r R,
    fun x hx => myCutoff_eq_one (x₀ := x₀) hR hx,
    myCutoff_support_subset x₀ hR,
    fun x => myCutoff_fderiv_bound x₀ hR x⟩, trivial⟩

omit [NeZero d] in
theorem Lp_approx_by_continuous_compactly_supported
    {f : E → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : MemLp f p volume)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧
      eLpNorm (f - g) p volume < δ := by
  obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < δ := by
    by_cases hδ_top : δ = ⊤
    · exact ⟨1, one_pos, hδ_top ▸ ENNReal.ofReal_lt_top⟩
    · have hδ_lt_top : δ < ⊤ := lt_top_iff_ne_top.mpr hδ_top
      refine ⟨(δ / 2).toReal,
        ENNReal.toReal_pos (ENNReal.div_pos hδ.ne' (by norm_num)).ne'
          (ENNReal.div_lt_top hδ_lt_top.ne (by norm_num)).ne, ?_⟩
      calc
        ENNReal.ofReal (δ / 2).toReal = δ / 2 :=
          ENNReal.ofReal_toReal (ENNReal.div_lt_top hδ_lt_top.ne (by norm_num)).ne
        _ < δ := ENNReal.half_lt_self hδ.ne' hδ_top
  obtain ⟨g, hg_supp, hg_smooth, hg_norm⟩ := hf.exist_eLpNorm_sub_le hp' hp hε_pos
  exact ⟨g, hg_smooth.continuous, hg_supp, lt_of_le_of_lt hg_norm hε_lt⟩


end DeGiorgi
