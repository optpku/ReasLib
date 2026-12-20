/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.HarmonicDecay
import ReasLib.Geometry.DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Laplacian
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.Harmonic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace InnerProductSpace

theorem HarmonicOnNhd.comp_linearIsometryEquiv
    {E G F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} {U : Set G} (hf : HarmonicOnNhd f U) (e : E ≃ₗᵢ[ℝ] G) :
    HarmonicOnNhd (f ∘ e) (e ⁻¹' U) := by
  intro x hx
  refine ⟨(hf (e x) hx).1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt, ?_⟩
  have hh := e.continuous.continuousAt.preimage_mem_nhds (hf (e x) hx).2
  filter_upwards [hh] with y hy
  rw [LinearIsometryEquiv.laplacian_comp e f y]
  exact hy

end InnerProductSpace

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

open DeGiorgi

/-- Transport both gradient estimates through the real isometry between the
complex plane and the coordinate plane. The comparison vector is arbitrary. -/
theorem harmonic_integral_gradient_decay {f : V → ℝ} {c : V} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : HarmonicOnNhd f (Metric.ball c R)) (p : V)
    (hi : IntegrableOn (fun x => ‖smoothGradField f x - p‖ ^ 2) (Metric.ball c R)) :
    (∫ x in Metric.ball c r, ‖smoothGradField f x - p‖ ^ 2) ≤
        (r / R) ^ 2 * ∫ x in Metric.ball c R, ‖smoothGradField f x - p‖ ^ 2 ∧
    (∫ x in Metric.ball c r, ‖smoothGradField f x - smoothGradField f c‖ ^ 2) ≤
        (r / R) ^ 4 * ∫ x in Metric.ball c R, ‖smoothGradField f x - p‖ ^ 2 := by
  let e := Complex.orthonormalBasisOneI.repr
  let g := f ∘ e
  have hg : HarmonicOnNhd g (Metric.ball (e.symm c) R) := by
    simpa only [e.preimage_ball] using hf.comp_linearIsometryEquiv e
  have hd (j : Fin 2) (z : ℂ) : fderiv ℝ g z (Complex.orthonormalBasisOneI j) =
      smoothGradField f (e z) j := by
    rw [show g = f ∘ e.toContinuousLinearEquiv by rfl, e.toContinuousLinearEquiv.comp_right_fderiv]
    change fderiv ℝ f (e z) (e (Complex.orthonormalBasisOneI j)) = _
    rw [show e (Complex.orthonormalBasisOneI j) = EuclideanSpace.single j 1 from
      Complex.orthonormalBasisOneI.repr_self j]
    rfl
  have h0 := hd 0
  have h1 := hd 1
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsq (z : ℂ) (q : V) :
      (fderiv ℝ g z 1 - q 0) ^ 2 + (fderiv ℝ g z Complex.I - q 1) ^ 2 =
        ‖smoothGradField f (e z) - q‖ ^ 2 := by
    rw [h0, h1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hm (s : ℝ) : MeasurePreserving e (volume.restrict (Metric.ball (e.symm c) s))
      (volume.restrict (Metric.ball c s)) := by
    rw [← e.preimage_ball]
    exact e.measurePreserving.restrict_preimage Metric.isOpen_ball.measurableSet
  have hint (s : ℝ) (q : V) : (∫ z in Metric.ball (e.symm c) s,
      ‖smoothGradField f (e z) - q‖ ^ 2) = ∫ x in Metric.ball c s, ‖smoothGradField f x - q‖ ^ 2 :=
    (hm s).integral_comp e.toMeasurableEquiv.measurableEmbedding
      (fun x => ‖smoothGradField f x - q‖ ^ 2)
  have hh := harmonic_integral_derivative_decay hr hrR hg (p 0) (p 1) (by
    simp_rw [hsq]
    exact (hm R).integrable_comp_of_integrable hi)
  rw [h0 (e.symm c), h1 (e.symm c), e.apply_symm_apply] at hh
  simp_rw [hsq, hint] at hh
  exact hh

theorem harmonic_integral_gradient_sq_le_radius_ratio_sq
    {f : V → ℝ} {c : V} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 2)
    (hf : HarmonicOnNhd f (Metric.ball c R))
    (hi : IntegrableOn (fun x => ∑ j : Fin 2,
      (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2) (Metric.ball c R)) :
    (∫ x in Metric.ball c r, ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2) ≤
      16 * (r / R) ^ 2 * ∫ x in Metric.ball c R,
        ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2 := by
  have h := (harmonic_integral_gradient_decay hr (by linarith : r ≤ R) hf 0 (by
    simpa only [sub_zero, EuclideanSpace.real_norm_sq_eq, smoothGradField] using hi)).1
  simp only [sub_zero, EuclideanSpace.real_norm_sq_eq, smoothGradField] at h
  rw [mul_assoc]
  exact h.trans (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num))

theorem harmonic_integral_gradient_sub_center_sq_le_radius_ratio_pow_four
    {f : V → ℝ} {c : V} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hf : HarmonicOnNhd f (Metric.ball c R)) (p : V)
    (hi : IntegrableOn (fun x => ∑ j : Fin 2,
      (fderiv ℝ f x (EuclideanSpace.single j 1) - p j) ^ 2) (Metric.ball c R)) :
    (∫ x in Metric.ball c r, ∑ j : Fin 2,
      (fderiv ℝ f x (EuclideanSpace.single j 1) - fderiv ℝ f c (EuclideanSpace.single j 1)) ^ 2) ≤
      256 * (r / R) ^ 4 * ∫ x in Metric.ball c R,
        ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1) - p j) ^ 2 := by
  have h := (harmonic_integral_gradient_decay hr (by linarith : r ≤ R) hf p (by
    simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, smoothGradField] using hi)).2
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, smoothGradField] at h
  rw [mul_assoc]
  exact h.trans (le_mul_of_one_le_left (mul_nonneg (by positivity)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num))

end DifferentialGeometry.Analysis

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem harmonicOnNhd_of_contDiffOn_ae_eq_weakly_harmonic
    {Ω U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω) {u f : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hf : ContDiffOn ℝ 2 f U)
    (hfu : f =ᵐ[volume.restrict U] u)
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    HarmonicOnNhd f U := by
  have hd := DeGiorgi.hasWeakDiv_zero_iff_integral_inner_smoothGradField.mpr hEuler
  let hw := (hu.restrict hU hUΩ).congr hfu.symm
  have hΔeq := laplacian_eq_of_contDiffOn_of_memW1p_hasWeakDiv (f := 0) hU
    (by norm_num) hw hf continuousOn_const (hd.restrict hUΩ)
  intro x hx
  refine ⟨hf.contDiffAt (hU.mem_nhds hx), ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hΔeq hy

/-- The classical representative and its gradient agree with the entire
Sobolev witness on the open domain, without shrinking it. -/
theorem exists_harmonic_ae_eq_of_weakly_harmonic [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    ∃ f : E → ℝ, HarmonicOnNhd f Ω ∧ u =ᵐ[volume.restrict Ω] f ∧
      hu.weakGrad =ᵐ[volume.restrict Ω] DeGiorgi.smoothGradField f := by
  obtain ⟨f, hf, he⟩ := exists_smooth_ae_eq_of_weakly_harmonic hΩ hu hEuler
  exact ⟨f, harmonicOnNhd_of_contDiffOn_ae_eq_weakly_harmonic hΩ .rfl hu
    (hf.of_le (by norm_cast)) he.symm hEuler, he,
    (hu.congr he).weakGrad_ae_eq_smoothGradField (by norm_num) hΩ (hf.of_le (by norm_cast))⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A single center value controls the oscillation on all smaller balls,
for every comparison vector on the large ball. -/
theorem weakGrad_decay_of_harmonic
    {u : E → ℝ} {c : E} {R : ℝ} (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball c R))
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (Metric.ball c R) φ →
      (∫ x in Metric.ball c R, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    ∃ v : E, ∀ (p : E) {r : ℝ}, 0 ≤ r → r ≤ R →
      (∫ x in Metric.ball c r, ‖hu.weakGrad x - p‖ ^ 2) ≤
          (r / R) ^ 2 * ∫ x in Metric.ball c R, ‖hu.weakGrad x - p‖ ^ 2 ∧
      (∫ x in Metric.ball c r, ‖hu.weakGrad x - v‖ ^ 2) ≤
          (r / R) ^ 4 * ∫ x in Metric.ball c R, ‖hu.weakGrad x - p‖ ^ 2 := by
  obtain ⟨f, hf, _, he⟩ := exists_harmonic_ae_eq_of_weakly_harmonic Metric.isOpen_ball hu hEuler
  have ha (s : ℝ) (hs : s ≤ R) (p : E) : (fun x => ‖hu.weakGrad x - p‖ ^ 2) =ᵐ[
      volume.restrict (Metric.ball c s)] (fun x => ‖DeGiorgi.smoothGradField f x - p‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hs) he] with x hx
    exact congrArg (fun w => ‖w - p‖ ^ 2) hx
  refine ⟨DeGiorgi.smoothGradField f c, ?_⟩
  intro p r hr hrR
  let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn (fun x => ‖hu.weakGrad x - p‖ ^ 2) (Metric.ball c R) :=
    (hu.weakGrad_memLp.sub (memLp_const p)).norm.integrable_sq
  simp only [integral_congr_ae (ha r hrR _), integral_congr_ae (ha R le_rfl _)]
  exact harmonic_integral_gradient_decay hr hrR hf p (hi.congr (ha R le_rfl p))

theorem integral_weakGrad_sq_le_radius_ratio_sq_of_harmonic
    {u : E → ℝ} {c : E} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball c R))
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (Metric.ball c R) φ →
      (∫ x in Metric.ball c R, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    (∫ x in Metric.ball c r, ‖hu.weakGrad x‖ ^ 2) ≤
      64 * (r / R) ^ 2 * ∫ x in Metric.ball c R, ‖hu.weakGrad x‖ ^ 2 := by
  obtain ⟨_, hv⟩ := weakGrad_decay_of_harmonic hu hEuler
  have h := (hv 0 hr (by linarith : r ≤ R)).1
  simp only [sub_zero] at h
  rw [mul_assoc]
  exact h.trans (le_mul_of_one_le_left
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) (by norm_num))

theorem exists_integral_weakGrad_sub_sq_le_radius_ratio_pow_four_of_harmonic
    {u : E → ℝ} {c : E} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 8)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball c R)) (p : E)
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (Metric.ball c R) φ →
      (∫ x in Metric.ball c R, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    ∃ v : E, (∫ x in Metric.ball c r, ‖hu.weakGrad x - v‖ ^ 2) ≤
      4096 * (r / R) ^ 4 * ∫ x in Metric.ball c R, ‖hu.weakGrad x - p‖ ^ 2 := by
  obtain ⟨v, hv⟩ := weakGrad_decay_of_harmonic hu hEuler
  rw [mul_assoc]
  exact ⟨v, (hv p hr (by linarith : r ≤ R)).2.trans (le_mul_of_one_le_left
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) (by norm_num))⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
