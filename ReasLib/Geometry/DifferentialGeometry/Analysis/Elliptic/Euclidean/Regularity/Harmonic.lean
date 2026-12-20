/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Euclidean.LaplaceCoefficient

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private def laplaceForm :
    NirenbergEuclidean.SmoothEllipticBilinearForm d (Set.univ : Set E) where
  a := fun _ => 1
  c := fun _ => 0
  symm := by
    intro _ i j
    simp only [Matrix.one_apply, eq_comm]
  smooth_a := fun _ _ => contDiff_const
  smooth_c := contDiff_const
  lam := 1
  capLam := 1
  ellipticity_pos := zero_lt_one
  ellipticity_le_upper := le_rfl
  coercive := fun _ _ v => by
    rw [one_mul, DeGiorgi.matMulE_one, real_inner_self_eq_norm_sq]

private theorem isSolution_laplaceCoeff_of_integral_inner_weakGrad_smoothGrad_eq_zero
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hweak : ∀ (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    DeGiorgi.IsSolution (DeGiorgi.EllipticCoeff.identity d Ω) u := by
  apply DeGiorgi.isHomogeneousWeakSolution_isSolution
  refine ⟨hu.memW1p, ?_⟩
  apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn hΩ (DeGiorgi.EllipticCoeff.identity d Ω)
    (fun _ => 0) (by intros; simp) (by intros; simp) 0 (by intros; simp) hu
  intro φ hφ
  simpa only [DeGiorgi.bilinFormOfCoeff_identity, DeGiorgi.smoothTestWitness] using hweak φ hφ

theorem memWkp_of_integral_inner_weakGrad_smoothGrad_eq_zero
    (k : ℕ) {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hV_compact : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hweak : ∀ (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    MemWkp (d := d) k 2 u V := by
  exact (isSolution_laplaceCoeff_of_integral_inner_weakGrad_smoothGrad_eq_zero
    hΩ hu hweak).memWkp k hΩ hV hV_compact hV_sub laplaceForm
      (rho := 1) one_ne_zero (by intros; simp only [DeGiorgi.EllipticCoeff.identity, laplaceForm, one_mul])

/-- A weakly harmonic function has a single smooth representative on its entire
open domain. No compact containment or boundary regularity is needed. -/
theorem exists_smooth_ae_eq_of_weakly_harmonic
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hweak : ∀ (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) v Ω ∧
      u =ᵐ[volume.restrict Ω] v := by
  exact (isSolution_laplaceCoeff_of_integral_inner_weakGrad_smoothGrad_eq_zero hΩ hu hweak)
    |>.exists_contDiffOn_ae_eq hΩ laplaceForm (fun _ _ => rfl)

@[deprecated_arg hV _hV (since := "2026-12-15"),
  deprecated_arg hV_compact _hV_compact (since := "2026-12-15")]
theorem exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
    {Ω V : Set E} (hΩ : IsOpen Ω) (_hV : IsOpen V)
    (_hV_compact : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hweak : ∀ (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) v V ∧
      u =ᵐ[volume.restrict V] v := by
  obtain ⟨v, hv, he⟩ := exists_smooth_ae_eq_of_weakly_harmonic hΩ hu hweak
  have h := subset_closure.trans hV_sub
  exact ⟨v, hv.mono h, ae_restrict_of_ae_restrict_of_subset h he⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
