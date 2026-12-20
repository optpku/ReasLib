/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative
import Mathlib.MeasureTheory.Measure.OpenPos

section

noncomputable section

open MeasureTheory Set

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_mul_test
    {Ω : Set E} (hΩ : IsOpen Ω) {f φ : E → ℝ}
    (hf : ContinuousOn f Ω) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    Integrable (fun x => f x * φ x) :=
  ((hf.mul hφ.continuousOn).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left

theorem hasWeakDiv_of_contDiffOn
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : ∀ i : Fin d, ContDiffOn ℝ 1 (fun x => F x i) Ω) :
    HasWeakDiv (fun x => ∑ i : Fin d,
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) F Ω := by
  intro φ hφ hφc hφs
  have hI (i : Fin d) : Integrable (fun x =>
      F x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) :=
    (integrable_mul_test hΩ (hF i).continuousOn
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hφs)).restrict
  have hD (i : Fin d) : Integrable (fun x =>
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) * φ x)
      (volume.restrict Ω) :=
    (integrable_mul_test hΩ
      (((hF i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
      hφ.continuous hφc hφs).restrict
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp_rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_contDiffOn
    hΩ (hF _) _ φ hφ hφc hφs]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hD i)]
  simp only [Finset.sum_mul]

theorem HasWeakDiv.ae_eq_of_locallyIntegrableOn
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} {F : E → E}
    (hf : HasWeakDiv f F Ω) (hg : HasWeakDiv g F Ω)
    (hfi : LocallyIntegrableOn f Ω volume) (hgi : LocallyIntegrableOn g Ω volume) :
    f =ᵐ[volume.restrict Ω] g := by
  apply hΩ.ae_eq_restrict_of_setIntegral_contDiff_mul_eq hfi hgi
  intro φ hd hc hs
  exact neg_injective ((hf φ hd hc hs).symm.trans (hg φ hd hc hs))

theorem HasWeakDiv.eqOn_of_continuousOn
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} {F : E → E}
    (hf : HasWeakDiv f F Ω) (hg : HasWeakDiv g F Ω)
    (hfc : ContinuousOn f Ω) (hgc : ContinuousOn g Ω) : EqOn f g Ω := by
  exact volume.eqOn_open_of_ae_eq (hf.ae_eq_of_locallyIntegrableOn hΩ hg
    (hfc.locallyIntegrableOn hΩ.measurableSet) (hgc.locallyIntegrableOn hΩ.measurableSet))
    hΩ hfc hgc

theorem HasWeakDiv.eqOn_sum_fderiv
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {F : E → E}
    (h : HasWeakDiv f F Ω) (hf : ContinuousOn f Ω)
    (hF : ∀ i : Fin d, ContDiffOn ℝ 1 (fun x => F x i) Ω) :
    EqOn f (fun x => ∑ i : Fin d,
      fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) Ω := by
  apply h.eqOn_of_continuousOn hΩ (hasWeakDiv_of_contDiffOn hΩ hF) hf
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    ((hF i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem HasWeakDiv.sum_fderiv_eq_zero
    {Ω : Set V} (hΩ : IsOpen Ω) {F : V → V}
    (hdiv : HasWeakDiv 0 F Ω) (hF : ContDiffOn ℝ 1 F Ω) :
    ∀ x ∈ Ω, (∑ i : Fin d, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) = 0 := by
  intro x hx
  exact (hdiv.eqOn_sum_fderiv hΩ continuousOn_const
    (fun i => (contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hF) hx).symm

end DeGiorgi

end

end
