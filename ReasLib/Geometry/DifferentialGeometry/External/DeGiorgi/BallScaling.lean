/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.UnitBallApproximationCore.Approximation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakFormulation.WeightedEstimates

/-!
# Chapter 04: Scaling

This module packages the affine ball-to-unit-ball transport lemmas for the
weak-solution predicates introduced in `WeakFormulation`.

Its main role in the De Giorgi chain is to let the Harnack and Holder
arguments reapply unit-ball results on smaller balls without duplicating
scaling logic downstream.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Affine pullback along `z ↦ x₀ + R • z`, intended to transport functions
from `B(x₀, R)` to the unit ball. -/
noncomputable def rescaleToUnitBall
    {x₀ : E} {R : ℝ} (u : E → ℝ) : E → ℝ :=
  fun z => u (x₀ + R • z)

/-- Pull back an elliptic coefficient from `B(x₀, R)` to the unit ball. -/
noncomputable def rescaleCoeffToUnitBall
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R)) :
    EllipticCoeff d (Metric.ball (0 : E) 1) := by
  have h := quasiMeasurePreserving_add_smul_restrict volume x₀ hR.ne' (Metric.ball x₀ R)
  rw [Metric.preimage_ball_add_smul _ hR, div_self hR.ne'] at h
  refine
    { a := fun z => A.a (x₀ + R • z)
      lam := A.lam
      Λ := A.Λ
      measurable_comp := ?_
      hlam := A.hlam
      hΛ := A.hΛ
      coercive := h.ae A.coercive
      coercive_inv := h.ae A.coercive_inv }
  exact fun i j => (A.measurable_comp i j).comp h.measurable

/-- Pull back a normalized elliptic coefficient from `B(x₀, R)` to the unit
ball. -/
noncomputable def rescaleNormalizedCoeffToUnitBall
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R)) :
    NormalizedEllipticCoeff d (Metric.ball (0 : E) 1) := by
  refine ⟨rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A.1, by
    simp [rescaleCoeffToUnitBall]⟩

/-- Affine pushforward from the unit ball to `B(x₀, R)`. -/
noncomputable def transportFromUnitBall
    {x₀ : E} {R : ℝ} (u : E → ℝ) : E → ℝ :=
  fun x => u (R⁻¹ • (x - x₀))

omit [NeZero d] in
theorem rescaleToUnitBall_transportFromUnitBall
    {x₀ : E} {R : ℝ} (hR : 0 < R) (u : E → ℝ) :
    rescaleToUnitBall (d := d) (x₀ := x₀) (R := R)
      (transportFromUnitBall (d := d) (x₀ := x₀) (R := R) u) = u := by
  ext z
  have hsub : x₀ + R • z - x₀ = R • z := by
    abel
  simp [rescaleToUnitBall, transportFromUnitBall, hsub, smul_smul, inv_mul_cancel₀ hR.ne']

attribute [simp] rescaleToUnitBall_transportFromUnitBall

/-- Rescaling a unit-ball witness to a witness on `B(x₀, R)`. -/
noncomputable def MemW1pWitness.transportFromUnitBall
    {p : ENNReal} {x₀ : E} {R : ℝ} {u : E → ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness p u (Metric.ball (0 : E) 1)) :
    MemW1pWitness p (transportFromUnitBall (d := d) (x₀ := x₀) (R := R) u)
      (Metric.ball x₀ R) :=
  (hw.compInvSmulSub x₀ hR.ne').restrict Metric.isOpen_ball (by
    rw [Metric.preimage_ball_inv_smul_sub _ hR, mul_one])

omit [NeZero d] in
@[simp] theorem MemW1pWitness.transportFromUnitBall_weakGrad
    {p : ENNReal} {x₀ : E} {R : ℝ} {u : E → ℝ} (hR : 0 < R)
    (hw : MemW1pWitness p u (Metric.ball (0 : E) 1)) :
    (hw.transportFromUnitBall (x₀ := x₀) hR).weakGrad =
      fun x => R⁻¹ • hw.weakGrad (R⁻¹ • (x - x₀)) := rfl

omit [NeZero d] in
/-- Transport zero-trace Sobolev test functions from the unit ball to
`B(x₀, R)`. -/
theorem MemW01p.transportFromUnitBall {p : ENNReal} [Fact (1 ≤ p)]
    {x₀ : E} {R : ℝ} {u : E → ℝ}
    (hR : 0 < R)
    (hu : MemW01p p u (Metric.ball (0 : E) 1)) :
    MemW01p p (DeGiorgi.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) u)
      (Metric.ball x₀ R) := by
  simpa only [DeGiorgi.transportFromUnitBall, Metric.preimage_ball_inv_smul_sub _ hR, mul_one]
    using! hu.comp_inv_smul_sub x₀ hR.ne'

private lemma bilinForm_rescaleToUnitBall
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u φ : E → ℝ}
    (hu : MemW1pWitness 2 u (Metric.ball x₀ R))
    (hφ : MemW1pWitness 2 φ (Metric.ball (0 : E) 1)) :
    bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A)
      (hu.rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR) hφ =
      ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) *
        bilinFormOfCoeff A hu
          (hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR) := by
  let huR := hu.rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR
  let hφB := hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hpoint :
      ∀ z : E,
        bilinFormIntegrandOfCoeff
            (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ z =
          R ^ (2 : ℕ) *
            bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
    intro z
    have hmat :
        matMulE (A.a (x₀ + R • z)) (R • hu.weakGrad (x₀ + R • z)) =
          R • matMulE (A.a (x₀ + R • z)) (hu.weakGrad (x₀ + R • z)) := by
      ext i
      simp [matMulE_apply, Matrix.mulVec_smul, Pi.smul_apply]
    have hgrad :
        hφ.weakGrad z = R • hφB.weakGrad (x₀ + R • z) := by
      simp only [hφB, MemW1pWitness.transportFromUnitBall_weakGrad, add_sub_cancel_left,
        inv_smul_smul₀ hR.ne', smul_inv_smul₀ hR.ne']
    calc
      bilinFormIntegrandOfCoeff
          (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ z
          = ⟪matMulE (A.a (x₀ + R • z)) (R • hu.weakGrad (x₀ + R • z)),
              hφ.weakGrad z⟫_ℝ := by
                simp [bilinFormIntegrandOfCoeff, huR, rescaleCoeffToUnitBall,
                  MemW1pWitness.rescaleToUnitBall_weakGrad]
      _ = ⟪R • matMulE (A.a (x₀ + R • z)) (hu.weakGrad (x₀ + R • z)),
            R • hφB.weakGrad (x₀ + R • z)⟫_ℝ := by rw [hmat, hgrad]
      _ = R ^ (2 : ℕ) *
            bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
            simp [bilinFormIntegrandOfCoeff, inner_smul_left, inner_smul_right,
              pow_two, mul_assoc]
  unfold bilinFormOfCoeff
  calc
    ∫ z in Metric.ball (0 : E) 1,
        bilinFormIntegrandOfCoeff
          (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ z
        = ∫ z in Metric.ball (0 : E) 1,
            R ^ (2 : ℕ) * bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
              apply integral_congr_ae
              filter_upwards with z
              exact hpoint z
    _ = R ^ (2 : ℕ) * ∫ z in Metric.ball (0 : E) 1,
          bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
            rw [integral_const_mul]
    _ = R ^ (2 : ℕ) *
          ((R ^ Module.finrank ℝ E)⁻¹ *
            ∫ x in Metric.ball x₀ R, bilinFormIntegrandOfCoeff A hu hφB x) := by
              rw [Measure.setIntegral_ball_add_smul volume (bilinFormIntegrandOfCoeff A hu hφB)
                x₀ _ hR, mul_one, smul_eq_mul]
    _ = ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) *
          ∫ x in Metric.ball x₀ R, bilinFormIntegrandOfCoeff A hu hφB x := by
            ring
    _ = ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) *
          bilinFormOfCoeff A hu hφB := by
            rfl

/-- Transport subsolutions on `B(x₀, R)` to the unit ball via affine pullback. -/
theorem rescaleToUnitBall_isSubsolution
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hsub : IsSubsolution A u) :
    IsSubsolution (rescaleCoeffToUnitBall (d := d) hR A)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
  rcases hsub with ⟨hu_mem, hsub_ineq⟩
  let hu : MemW1pWitness 2 u (Metric.ball x₀ R) := DeGiorgi.MemW1p.someWitness hu_mem
  let huR := hu.rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR
  refine ⟨huR.memW1p, ?_⟩
  intro hu' φ hφ0 hφ hφ_nonneg
  let hφB := hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hφB0 :
      MemH01 (DeGiorgi.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) φ)
        (Metric.ball x₀ R) :=
    MemW01p.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR hφ0
  have hball : bilinFormOfCoeff A hu hφB ≤ 0 := by
    exact hsub_ineq hu _ hφB0 hφB (by
      intro x
      exact hφ_nonneg (R⁻¹ • (x - x₀)))
  have hconst_nonneg : 0 ≤ ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ) : ℝ) := by
    positivity
  calc
    bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) hu' hφ
        = bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ := by
            exact bilinFormOfCoeff_eq_left Metric.isOpen_ball _ hu' huR hφ
    _ = ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) * bilinFormOfCoeff A hu hφB := by
          simpa [huR, hφB] using bilinForm_rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR A hu hφ
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hconst_nonneg hball

/-- Transport supersolutions on `B(x₀, R)` to the unit ball via affine
pullback. -/
theorem rescaleToUnitBall_isSupersolution
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hsuper : IsSupersolution A u) :
    IsSupersolution (rescaleCoeffToUnitBall (d := d) hR A)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
  rcases hsuper with ⟨hu_mem, hsuper_ineq⟩
  let hu : MemW1pWitness 2 u (Metric.ball x₀ R) := DeGiorgi.MemW1p.someWitness hu_mem
  let huR := hu.rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR
  refine ⟨huR.memW1p, ?_⟩
  intro hu' φ hφ0 hφ hφ_nonneg
  let hφB := hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hφB0 :
      MemH01 (DeGiorgi.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) φ)
        (Metric.ball x₀ R) :=
    MemW01p.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR hφ0
  have hball : 0 ≤ bilinFormOfCoeff A hu hφB := by
    exact hsuper_ineq hu _ hφB0 hφB (by
      intro x
      exact hφ_nonneg (R⁻¹ • (x - x₀)))
  have hconst_nonneg : 0 ≤ ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ) : ℝ) := by
    positivity
  calc
    0 ≤ ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) * bilinFormOfCoeff A hu hφB :=
      mul_nonneg hconst_nonneg hball
    _ = bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ := by
          symm
          simpa [huR, hφB] using bilinForm_rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR A hu hφ
    _ = bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) hu' hφ := by
          symm
          exact bilinFormOfCoeff_eq_left Metric.isOpen_ball _ hu' huR hφ

/-- Transport solutions on `B(x₀, R)` to the unit ball via affine pullback. -/
theorem rescaleToUnitBall_isSolution
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hsol : IsSolution A u) :
    IsSolution (rescaleCoeffToUnitBall (d := d) hR A)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
  exact ⟨rescaleToUnitBall_isSubsolution (d := d) (x₀ := x₀) (R := R) hR A hsol.1,
    rescaleToUnitBall_isSupersolution (d := d) (x₀ := x₀) (R := R) hR A hsol.2⟩

/-- Transport homogeneous weak solutions on `B(x₀, R)` to the unit ball via
affine pullback. -/
theorem rescaleToUnitBall_isHomogeneousWeakSolution
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hweak : IsHomogeneousWeakSolution A u) :
    IsHomogeneousWeakSolution (rescaleCoeffToUnitBall (d := d) hR A)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
  rcases hweak with ⟨hu_mem, hweak_eq⟩
  let hu : MemW1pWitness 2 u (Metric.ball x₀ R) := DeGiorgi.MemW1p.someWitness hu_mem
  let huR := hu.rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR
  refine ⟨huR.memW1p, ?_⟩
  intro hu' φ hφ0 hφ
  let hφB := hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hφB0 :
      MemH01 (DeGiorgi.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) φ)
        (Metric.ball x₀ R) :=
    MemW01p.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR hφ0
  have hball : bilinFormOfCoeff A hu hφB = 0 :=
    hweak_eq hu _ hφB0 hφB
  calc
    bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) hu' hφ
        = bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ := by
            exact bilinFormOfCoeff_eq_left Metric.isOpen_ball _ hu' huR hφ
    _ = ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) * bilinFormOfCoeff A hu hφB := by
          simpa [huR, hφB] using bilinForm_rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR A hu hφ
    _ = 0 := by rw [hball]; ring

end DeGiorgi
