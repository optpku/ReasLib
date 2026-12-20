/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.CoefficientDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakFormulation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakFormulation.ExistenceTheory

noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem weakGrad_apply_ae_eq_chosen
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {u : E → ℝ} (hu : MemW1pWitness p u Omega) (i : Fin d) :
    (fun x => hu.weakGrad x i) =ᵐ[volume.restrict Omega]
      chosenWeakPartialOrZero p i u Omega :=
  HasWeakPartialDeriv.ae_eq hOmega (hu.isWeakGrad i)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p i)
    ((hu.weakGrad_component_memLp i).locallyIntegrable hp)
    ((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p i).locallyIntegrable hp)

theorem hasWeakDiv_matMulE_chosenWeakPartialOrZero
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega) :
    HasWeakDiv (fun x => -(chosenWeakPartialOrZero 2 l f Omega x +
      rho * coefficientDerivativeSource 2 a u Omega l x))
      (fun x => matMulE (A.a x) (hw.weakGrad x)) Omega := by
  intro ψ hψ hc hs
  let B (j i : Fin d) (x : E) := a x i j
  let w := fun j => chosenWeakPartialOrZero 2 j u Omega
  let z := fun j => chosenWeakPartialOrZero 2 l (w j) Omega
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpair (G : E → E) (Y : Fin d → E → ℝ)
      (he : ∀ᵐ x ∂volume.restrict Omega, ∀ j, G x j = Y j x) (φ : E → ℝ) :
      (∫ x in Omega, ∑ i, matMulE (A.a x) (G x) i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        rho * ∫ x in Omega, fluxPairing B Y φ x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hOmega.measurableSet, he] with x hx hY
    simp only [matMulE_apply, Matrix.mulVec, dotProduct, fluxPairing, Finset.sum_mul,
      Finset.mul_sum, hcoeff x hx, hY, mul_assoc, B]
    exact Finset.sum_comm
  have heU : ∀ᵐ x ∂volume.restrict Omega, ∀ j, hu.weakGrad x j = w j x :=
    ae_all_iff.mpr fun i => weakGrad_apply_ae_eq_chosen hp hOmega hu i
  have heW : ∀ᵐ x ∂volume.restrict Omega, ∀ j, hw.weakGrad x j = z j x :=
    ae_all_iff.mpr fun i => (weakGrad_apply_ae_eq_chosen hp hOmega hw i).trans
      (chosenWeakPartialOrZero_comm_ae hp hOmega hu2 l i)
  let φ := fun x => fderiv ℝ ψ x (EuclideanSpace.single l 1)
  have hd : ContDiff ℝ (⊤ : ℕ∞) φ := (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hb := ((bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hOmega hu hf.1).mp hweak)
    φ hd (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  obtain ⟨hI,hmain⟩ := integral_fluxPairing_fderiv hp hOmega (A := B) (v := w)
    (fun j i => (ha i j).contDiffOn) (fun j => (hu2.chosenWeakPartial_mem j).memW1p) l hψ hc hs
  dsimp only [φ] at hb
  rw [hpair _ _ heU, hmain] at hb
  simp only [neg_mul, integral_neg, neg_neg] at hb
  rw [chosenWeakPartialOrZero_isWeakPartial_of_mem hf l ψ hψ hc hs] at hb
  have hdf : Integrable (fun x => chosenWeakPartialOrZero 2 l f Omega x * ψ x)
      (volume.restrict Omega) := by
    simpa only [one_mul] using
      ((chosenWeakPartialOrZero_memLp_of_mem hf l).locallyIntegrable hp).mul_test
        (a := fun _ => 1) continuousOn_const hψ.continuous hc hs
  rw [hpair _ _ heW]
  simp only [neg_mul, integral_neg, neg_neg, add_mul, mul_assoc, coefficientDerivativeSource]
  erw [integral_add hdf (hI.const_mul rho), integral_const_mul]
  dsimp only [B, z, w] at hb ⊢
  linarith

theorem bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral_of_isSmoothTestOn
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    {phi : E → ℝ} (hphi : IsSmoothTestOn Omega phi) :
    bilinFormOfCoeff A hw (smoothTestWitness hOmega hphi) =
      ∫ x in Omega, (chosenWeakPartialOrZero 2 l f Omega x +
        rho * coefficientDerivativeSource 2 a u Omega l x) * phi x := by
  have h := hasWeakDiv_matMulE_chosenWeakPartialOrZero hOmega hu hweak hf ha hcoeff hu2 l hw
    phi hphi.1 hphi.2.1 hphi.2.2
  simp only [neg_mul, integral_neg, neg_neg] at h
  simpa [bilinFormOfCoeff, bilinFormIntegrandOfCoeff, PiLp.inner_apply,
    smoothTestWitness, smoothGradField, mul_comm] using! h

theorem bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
    {Omega : Set E} (hOmega : IsOpen Omega) (hcompact : IsCompact (closure Omega))
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    (v : E → ℝ) (hv0 : MemH01 v Omega) (hv : MemW1pWitness 2 v Omega) :
    bilinFormOfCoeff A hw hv =
      ∫ x in Omega, (chosenWeakPartialOrZero 2 l f Omega x +
        rho * coefficientDerivativeSource 2 a u Omega l x) * v x :=
  (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hOmega hw
    ((chosenWeakPartialOrZero_memLp_of_mem hf l).add
      ((memLp_coefficientDerivativeSource hOmega.measurableSet hcompact ha hu2 l).const_mul rho))).mpr
    (hasWeakDiv_matMulE_chosenWeakPartialOrZero hOmega hu hweak hf ha hcoeff hu2 l hw) v hv0 hv

theorem IsSolution.bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
    {Omega : Set E} (hOmega : IsOpen Omega) (hcompact : IsCompact (closure Omega))
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    (v : E → ℝ) (hv0 : MemH01 v Omega) (hv : MemW1pWitness 2 v Omega) :
    bilinFormOfCoeff A hw hv =
      ∫ x in Omega, (rho * coefficientDerivativeSource 2 a u Omega l x) * v x := by
  let hu := MemW1p.someWitness hu2.memW1p
  have hweak : ∀ z, MemH01 z Omega → ∀ hz : MemW1pWitness 2 z Omega,
      bilinFormOfCoeff A hu hz = ∫ x in Omega, (0 : ℝ) * z x := by
    intro z hz0 hz
    simpa only [zero_mul, integral_zero] using hsol.bilinFormOfCoeff_eq_zero hOmega hu hz0 hz
  rw [DeGiorgi.bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral hOmega hcompact hu hweak
    (MemWkp_zero_fun (k := 1) (by norm_num) hOmega).memW1p ha hcoeff hu2 l hw v hv0 hv]
  apply integral_congr_ae
  filter_upwards [chosenWeakPartialOrZero_ae_zero_of_ae_zero (p := 2) (by norm_num) hOmega
    (Eventually.of_forall fun _ => rfl) l] with x hx
  rw [hx, zero_add]

end DeGiorgi
