/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

open DifferentialGeometry.Analysis.Sobolev.Euclidean

/-- A locally integrable weak gradient of a classical function agrees with
its pointwise gradient on the whole open set. -/
theorem HasWeakGrad.ae_eq_smoothGradField {Ω : Set V} (hΩ : IsOpen Ω)
    {u : V → ℝ} {G : V → V} (hgrad : HasWeakGrad G u Ω)
    (hG : ∀ i, LocallyIntegrableOn (fun x => G x i) Ω volume)
    (hc : ContDiffOn ℝ 1 u Ω) :
    G =ᵐ[volume.restrict Ω] smoothGradField u := by
  have hcomp (j : Fin d) : (fun x => G x j) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    refine (hgrad j).ae_eq_of_locallyIntegrableOn hΩ
      (hasWeakPartialDeriv_of_contDiffOn hΩ hc j) (hG j) ?_
    exact ((hc.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn hΩ.measurableSet
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  ext j
  exact hx j

theorem MemW1pWitness.weakGrad_ae_eq_smoothGradField
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : MemW1pWitness p u Ω) (hc : ContDiffOn ℝ 1 u Ω) :
    hu.weakGrad =ᵐ[volume.restrict Ω] smoothGradField u := by
  exact hu.isWeakGrad.ae_eq_smoothGradField hΩ
    (fun j => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hu.weakGrad_component_memLp j).locallyIntegrable hp)) hc

end DeGiorgi
