/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests
import ReasLib.Geometry.DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.ClassicalDivergence
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem laplacian_eq_sum_euclidean_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x = ∑ j : Fin d,
      fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)) (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]

theorem integral_mul_laplacian_eq_neg_integral_weak_gradient_of_locallyIntegrableOn
    {Ω : Set E} {u : E → ℝ} {G : E → E}
    (hu : LocallyIntegrableOn u Ω volume)
    (hG : ∀ j, LocallyIntegrableOn (fun x => G x j) Ω volume)
    (hgrad : DeGiorgi.HasWeakGrad G u Ω)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, u x * Laplacian.laplacian φ x) =
      -∫ x in Ω, inner ℝ (G x) (DeGiorgi.smoothGradField φ x) := by
  let D (j : Fin d) (x : E) := fderiv ℝ φ x (EuclideanSpace.single j 1)
  have hD (j : Fin d) : ContDiff ℝ ∞ (D j) :=
    (hφ.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hDc (j : Fin d) : HasCompactSupport (D j) := hφ.2.1.fderiv_apply ℝ _
  have hDs (j : Fin d) : tsupport (D j) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2
  have hweak (j : Fin d) := hgrad j (D j) (hD j) (hDc j) (hDs j)
  have hleftI (j : Fin d) : IntegrableOn
      (fun x => u x * fderiv ℝ (D j) x (EuclideanSpace.single j 1)) Ω :=
    (hu.integrable_smul_right_of_hasCompactSupport
      (((hD j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hDc j).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (hDs j))).restrict
  have hrightI (j : Fin d) : IntegrableOn (fun x => G x j * D j x) Ω :=
    ((hG j).integrable_smul_right_of_hasCompactSupport (hD j).continuous (hDc j) (hDs j)).restrict
  simp_rw [laplacian_eq_sum_euclidean_fderiv (hφ.1.contDiffAt.of_le (by norm_cast)),
    Finset.mul_sum, DeGiorgi.inner_smoothGradField_eq_sum]
  rw [integral_finsetSum _ (fun j _ => hleftI j)]
  simp_rw [hweak]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hrightI j)]

theorem integral_mul_laplacian_eq_of_hasWeakDiv_of_locallyIntegrableOn
    {Ω : Set E} {u f : E → ℝ} {G : E → E}
    (hu : LocallyIntegrableOn u Ω volume)
    (hG : ∀ j, LocallyIntegrableOn (fun x => G x j) Ω volume)
    (hgrad : DeGiorgi.HasWeakGrad G u Ω) (hdiv : DeGiorgi.HasWeakDiv f G Ω)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, u x * Laplacian.laplacian φ x) = ∫ x in Ω, f x * φ x := by
  rw [integral_mul_laplacian_eq_neg_integral_weak_gradient_of_locallyIntegrableOn hu hG hgrad hφ]
  rw [DeGiorgi.hasWeakDiv_iff_integral_inner_smoothGradField.mp hdiv _ hφ, neg_neg]

theorem integral_mul_laplacian_eq_neg_integral_weak_gradient
    {Ω : Set E} {u : E → ℝ} {G : E → E}
    (hu : LocallyIntegrable u (volume.restrict Ω))
    (hG : ∀ j, LocallyIntegrable (fun x => G x j) (volume.restrict Ω))
    (hgrad : DeGiorgi.HasWeakGrad G u Ω)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, u x * Laplacian.laplacian φ x) =
      -∫ x in Ω, inner ℝ (G x) (DeGiorgi.smoothGradField φ x) := by
  exact integral_mul_laplacian_eq_neg_integral_weak_gradient_of_locallyIntegrableOn
    (locallyIntegrableOn_of_locallyIntegrable_restrict hu)
    (fun j => locallyIntegrableOn_of_locallyIntegrable_restrict (hG j)) hgrad hφ

theorem integral_mul_laplacian_eq_of_hasWeakDiv
    {Ω : Set E} {u f : E → ℝ} {G : E → E}
    (hu : LocallyIntegrable u (volume.restrict Ω))
    (hG : ∀ j, LocallyIntegrable (fun x => G x j) (volume.restrict Ω))
    (hgrad : DeGiorgi.HasWeakGrad G u Ω) (hdiv : DeGiorgi.HasWeakDiv f G Ω)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, u x * Laplacian.laplacian φ x) = ∫ x in Ω, f x * φ x := by
  exact integral_mul_laplacian_eq_of_hasWeakDiv_of_locallyIntegrableOn
    (locallyIntegrableOn_of_locallyIntegrable_restrict hu)
    (fun j => locallyIntegrableOn_of_locallyIntegrable_restrict (hG j)) hgrad hdiv hφ

local notation "V" => EuclideanSpace ℝ (Fin d)

theorem laplacian_eq_of_contDiffOn_of_hasWeakDiv
    {Ω : Set V} (hΩ : IsOpen Ω) {u f : V → ℝ}
    (hu2 : ContDiffOn ℝ 2 u Ω) (hf : ContinuousOn f Ω) {G : V → V}
    (hG : ∀ j, LocallyIntegrableOn (fun x => G x j) Ω volume)
    (hgrad : DeGiorgi.HasWeakGrad G u Ω) (hdiv : DeGiorgi.HasWeakDiv f G Ω) :
    EqOn (Laplacian.laplacian u) f Ω := by
  have hd : DeGiorgi.HasWeakDiv f (DeGiorgi.smoothGradField u) Ω :=
    hdiv.congr_ae EventuallyEq.rfl
      (hgrad.ae_eq_smoothGradField hΩ hG (hu2.of_le (by norm_num)))
  have hC := hu2.fderiv_of_isOpen hΩ (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have hs := hd.eqOn_sum_fderiv hΩ hf fun i =>
    hC.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))
  intro x hx
  rw [laplacian_eq_sum_euclidean_fderiv (hu2.contDiffAt (hΩ.mem_nhds hx))]
  exact (hs hx).symm

theorem laplacian_eq_of_contDiffOn_of_memW1p_hasWeakDiv
    {Ω : Set V} (hΩ : IsOpen Ω) {u f : V → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : DeGiorgi.MemW1pWitness p u Ω) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hf : ContinuousOn f Ω) (hdiv : DeGiorgi.HasWeakDiv f hu.weakGrad Ω) :
    EqOn (Laplacian.laplacian u) f Ω :=
  laplacian_eq_of_contDiffOn_of_hasWeakDiv hΩ hu2 hf
    (fun j => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hu.weakGrad_component_memLp j).locallyIntegrable hp)) hu.isWeakGrad hdiv

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
