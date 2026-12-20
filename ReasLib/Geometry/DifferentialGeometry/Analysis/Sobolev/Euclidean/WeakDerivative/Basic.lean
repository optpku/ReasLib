/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives

noncomputable section

open MeasureTheory Filter Set

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- Locality of weak derivatives. Local integrability on the smaller open set
suffices, including when the derivative is singular near its boundary. -/
theorem HasWeakPartialDeriv.ae_zero_on {Ω V : Set E} (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    {i : Fin d} {g u : E → ℝ} (hw : HasWeakPartialDeriv i g u Ω)
    (hg : LocallyIntegrableOn g V volume) (hu : u =ᵐ[volume.restrict V] (fun _ => 0)) :
    g =ᵐ[volume.restrict V] (fun _ => 0) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hV.measurableSet]
  apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg
  intro φ hφ hc hs
  have h := hw.restrict hV hVΩ φ hφ hc hs
  have hz : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict V] (fun _ => 0) := by
    filter_upwards [hu] with x hx
    rw [hx, zero_mul]
  rw [integral_congr_ae hz, integral_zero, eq_neg_iff_add_eq_zero, zero_add] at h
  have hoff : ∀ x ∉ V, φ x • g x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  simpa only [smul_eq_mul, mul_comm] using h

omit [NeZero d] in
theorem HasWeakPartialDeriv.ae_zero_off {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsClosed K)
    {i : Fin d} {g u : E → ℝ} (hw : HasWeakPartialDeriv i g u Ω)
    (hg : LocallyIntegrable g (volume.restrict Ω))
    (hu : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → u x = 0) :
    ∀ᵐ x ∂volume.restrict Ω, x ∉ K → g x = 0 := by
  rw [← ae_restrict_sdiff_iff hK.measurableSet] at hu ⊢
  exact hw.ae_zero_on (hΩ.sdiff hK) Set.sdiff_subset
    ((locallyIntegrableOn_of_locallyIntegrable_restrict hg).mono_set Set.sdiff_subset) hu

omit [NeZero d] in
theorem HasWeakPartialDeriv.lp_const_smul {j : Fin d} {Ω : Set E} {p q : ENNReal}
    {g : Lp ℝ p (volume.restrict Ω)} {f : Lp ℝ q (volume.restrict Ω)}
    (h : HasWeakPartialDeriv j g f Ω) (c : ℝ) :
    HasWeakPartialDeriv j (c • g : Lp ℝ p (volume.restrict Ω))
      (c • f : Lp ℝ q (volume.restrict Ω)) Ω :=
  (h.const_smul c).congr_ae (Lp.coeFn_smul c f).symm (Lp.coeFn_smul c g).symm

end DeGiorgi
