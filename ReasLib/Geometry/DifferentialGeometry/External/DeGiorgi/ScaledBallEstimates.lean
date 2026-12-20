/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-08-23: made affine rescaling identities explicit for the Mathlib 4.33 API
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallScaling
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Localization
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakHarnack


/-!
# Chapter 07: Scaled Moser Corollaries

This file packages the unit-ball Moser estimates from Chapter 06 into
arbitrary-ball corollaries using the affine transport machinery from
`BallScaling`.

The resulting theorems provide the arbitrary-ball interface used downstream in
the Harnack and Holder arguments.
-/

noncomputable section

open MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- `CWeakHarnack` with a built-in decidability check so that definitions
and constants that mention it need not carry an explicit `hd` proof. When
`2 < d` this equals `CWeakHarnack d hd`; otherwise it defaults to `1`. -/
noncomputable def CWeakHarnackOf (d : ℕ) [NeZero d] : ℝ :=
  if hd : 2 < (d : ℝ) then CWeakHarnack d hd else 1

theorem C_weakHarnack_of_eq (hd : 2 < (d : ℝ)) :
    CWeakHarnackOf d = CWeakHarnack d hd :=
  dite_eq_left hd

theorem one_le_C_weakHarnack_of : 1 ≤ CWeakHarnackOf d := by
  unfold CWeakHarnackOf
  split
  · next hd => exact one_le_C_weakHarnack hd
  · exact le_refl 1

/-- Moser `L^p → L∞` estimate on an arbitrary ball, in the same a.e.-power
format as the unit-ball Chapter 06 theorem. -/
theorem linfty_subsolution_Moser_on_ball
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p₀) (Metric.ball x₀ R) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2 : ℝ))),
      |max (u x) 0| ^ p₀ ≤
        CMoser d * A.1.Λ ^ ((d : ℝ) / 2) *
          (p₀ / (p₀ - 1)) ^ (d : ℝ) *
          ((R ^ Module.finrank ℝ E)⁻¹ *
            ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
  let uR : E → ℝ := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u
  let AR : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1) :=
    rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A
  have hsubR : IsSubsolution AR.1 uR := by
    change IsSubsolution
      (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A.1)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
    exact rescaleToUnitBall_isSubsolution (d := d) (x₀ := x₀) (R := R) hR A.1 hsub
  have hIntR :
      IntegrableOn (fun z => |max (uR z) 0| ^ p₀) (Metric.ball (0 : E) 1) volume := by
    dsimp [uR]
    have hposInt' :
        IntegrableOn (fun x => |max (u x) 0| ^ p₀) (Metric.ball x₀ (R * (1 : ℝ))) volume := by
      simpa using hposInt
    exact (integrableOn_comp_ball_add_smul_iff volume x₀ hR 1
      (fun x => |max (u x) 0| ^ p₀)).2 hposInt'
  have hInt_eq :
      ∫ z in Metric.ball (0 : E) 1, |max (uR z) 0| ^ p₀ ∂volume =
        (R ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume := by
    rw [show uR = fun z => u (x₀ + R • z) by rfl]
    simpa only [mul_one, smul_eq_mul] using Measure.setIntegral_ball_add_smul volume
      (fun x => |max (u x) 0| ^ p₀) x₀ 1 hR
  have hunit :
      ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        |max (u (x₀ + R • z)) 0| ^ p₀ ≤
          CMoser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    have hbase := linfty_subsolution_Moser (d := d) hd AR hp₀ hsubR hIntR
    rw [hInt_eq] at hbase
    rw [show uR = fun z => u (x₀ + R • z) by rfl,
      show AR.1.Λ = A.1.Λ by rfl] at hbase
    exact hbase
  have hmap_half :
      Measure.map (fun x : E => R⁻¹ • (x - x₀))
        (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))) =
      ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) := by
    rw [show R / 2 = R * (1 / 2 : ℝ) by ring]
    exact Measure.map_inv_smul_sub_restrict_ball volume x₀ hR _
  have hscaled :
      ∀ᵐ z ∂ ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        |max (u (x₀ + R • z)) 0| ^ p₀ ≤
          CMoser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    rw [ae_iff]
    rw [Measure.smul_apply]
    rw [ae_iff] at hunit
    rw [hunit]
    simp
  have hmap_event :
      ∀ᵐ z ∂ Measure.map (fun x : E => R⁻¹ • (x - x₀))
          (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))),
        |max (u (x₀ + R • z)) 0| ^ p₀ ≤
          CMoser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    rw [hmap_half]
    exact hscaled
  have htarget :
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2 : ℝ))),
        |max (u (x₀ + R • (R⁻¹ • (x - x₀)))) 0| ^ p₀ ≤
          CMoser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    exact ae_of_ae_map
      (((measurable_const_smul R⁻¹).comp (measurable_id.sub measurable_const)).aemeasurable)
      hmap_event
  filter_upwards [htarget] with x hx
  have hcancel : x₀ + R • (R⁻¹ • (x - x₀)) = x := by
    calc
      x₀ + R • (R⁻¹ • (x - x₀)) = x₀ + (R * R⁻¹) • (x - x₀) := by
        rw [smul_smul]
      _ = x₀ + (1 : ℝ) • (x - x₀) := by
        simp [hR.ne']
      _ = x := by
        simp
  simpa [hcancel] using hx

/-- Weak Harnack on an arbitrary ball, obtained by rescaling the unit-ball
Chapter 06 statement. -/
theorem weak_harnack_on_ball
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (((R ^ Module.finrank ℝ E)⁻¹ *
        ∫ x in Metric.ball x₀ (R / 4 : ℝ),
          |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume)) ^
          (((d : ℝ) - 2) / (q * (d : ℝ))) ≤
      (CWeakHarnack d hd / (1 - q) ^ (weakHarnackDecayExp d)) ^
        (A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf (fun z : E => u (x₀ + R • z))
          (volume.restrict (Metric.ball (0 : E) (1 / 4 : ℝ))) := by
  let uR : E → ℝ := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u
  let AR : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1) :=
    rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A
  have hposR : ∀ z ∈ Metric.ball (0 : E) 1, 0 < uR z := by
    intro z hz
    have hz_ball : x₀ + R • z ∈ Metric.ball x₀ R := by
      have hz' : z ∈ (fun y : E => x₀ + R • y) ⁻¹' Metric.ball x₀ (R * (1 : ℝ)) := by
        rw [affine_preimage_ball_mul (d := d) (x₀ := x₀) (R := R) (ρ := (1 : ℝ)) hR]
        exact hz
      simpa using hz'
    exact hu_pos (x₀ + R • z) hz_ball
  have hsuperR : IsSupersolution AR.1 uR := by
    change IsSupersolution
      (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A.1)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
    exact rescaleToUnitBall_isSupersolution (d := d) (x₀ := x₀) (R := R) hR A.1 hsuper
  have hInt_eq :
      ∫ z in Metric.ball (0 : E) (1 / 4 : ℝ),
          |uR z| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume =
        (R ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball x₀ (R / 4 : ℝ),
            |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume := by
    rw [show uR = fun z => u (x₀ + R • z) by rfl]
    rw [show R / 4 = R * (1 / 4 : ℝ) by ring]
    exact Measure.setIntegral_ball_add_smul volume
      (fun x => |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2))) x₀ _ hR
  have hbase := weak_harnack (d := d) hd AR hq hq1 hposR hsuperR
  rw [hInt_eq] at hbase
  rw [show uR = fun z => u (x₀ + R • z) by rfl,
    show AR.1.Λ = A.1.Λ by rfl] at hbase
  exact hbase

end DeGiorgi
