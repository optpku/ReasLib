/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Optimization.DFP.Polar.PhysicalRealization

/-!
# Polar coordinates for DFP search steps

Radial and tangential projections identify the radius ratio and step length and characterize existence of a positive search step.
-/

public section

noncomputable section

open scoped Matrix

namespace DFP.Polar.PhysicalRealization

/-- A balanced polar chord satisfies the search equation with the explicit positive step
coefficient when the matrix, off-diagonal, multiplier, sine, and radius factor have the
given positivity properties. -/
theorem positive_search_step (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hζ : 0 < ζ) (hsin : 0 < Real.sin δ) (hW : 0 < DFP.Polar.radiusRatioOf Z δ)
    (hr : rNext * DFP.Polar.radiusRatioOf Z δ = r) :
    0 < Z.det * Real.sin δ / (ζ * Z 0 1 * DFP.Polar.radiusRatioOf Z δ) ∧
      WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
        r • DFP.Polar.polarUnit θ) =
        (-(Z.det * Real.sin δ /
          (ζ * Z 0 1 * DFP.Polar.radiusRatioOf Z δ))) •
          ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
            (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
            WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ))) := by
  constructor
  · exact DFP.Polar.PhysicalRealization.stepLength_pos Z δ ζ hZ hC hζ hsin hW
  · exact DFP.Polar.PhysicalRealization.search_step Z θ δ r rNext ζ hr
      hZ.isHermitian hC.ne' hZ.det_pos.ne' hζ.ne' hW.ne'

/-- The radial and tangential coordinates of a chord between two polar points. -/
theorem chord_coordinates (θ δ r rNext : ℝ) :
    WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
      r • DFP.Polar.polarUnit θ) =
      DFP.Polar.rotationMatrix θ *ᵥ
        ![rNext * Real.cos δ - r, rNext * Real.sin δ] := by
  rw [DFP.Polar.rotationMatrix_def]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_add]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.sin_add]
    ring

/-- The physical search equation for a positive definite polar matrix with positive
off-diagonal entry implies the radial and tangential coordinate equations. -/
theorem search_coordinates (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ α : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hsearch : WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
      r • DFP.Polar.polarUnit θ) = (-α) •
        ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
          (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
          WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))) :
    rNext * Real.cos δ - r =
        -(α * (ζ * r * Z 0 1 / Z.det)) * DFP.Polar.omegaOf Z ∧
      rNext * Real.sin δ = α * (ζ * r * Z 0 1 / Z.det) := by
  rw [chord_coordinates,
    DFP.Polar.PhysicalRealization.inverseHessian_mul_gradient Z θ r ζ
      hZ.isHermitian hC.ne' hZ.det_pos.ne', ← Matrix.mulVec_smul,
    ← Matrix.mulVec_smul, smul_smul] at hsearch
  have hframe := congrArg ((DFP.Polar.rotationMatrix θ).transpose *ᵥ ·) hsearch
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp
      (DFP.Polar.PhysicalRealization.rotation_orthogonal θ),
    Matrix.one_mulVec, Matrix.one_mulVec] at hframe
  have hradial := congrFun hframe 0
  have htangent := congrFun hframe 1
  simp only [DFP.Polar.stepVOf_def, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hradial htangent
  constructor
  · nlinarith [hradial]
  · nlinarith [htangent]

/-- The actual search equation forces both the
radius ratio and the explicit step coefficient. -/
theorem search_determines_radius_and_step (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ α : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hr : 0 < r) (hrNext : 0 < rNext) (hζ : 0 < ζ)
    (hsearch : WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
      r • DFP.Polar.polarUnit θ) = (-α) •
        ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
          (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
          WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))) :
    r / rNext = DFP.Polar.radiusRatioOf Z δ ∧
      α = Z.det * Real.sin δ / (ζ * Z 0 1 * (r / rNext)) := by
  obtain ⟨hradial, htangent⟩ :=
    search_coordinates Z θ δ r rNext ζ α hZ hC hsearch
  have hbalance : rNext * DFP.Polar.radiusRatioOf Z δ = r := by
    rw [DFP.Polar.radiusRatioOf_def]
    rw [← htangent] at hradial
    nlinarith [hradial]
  constructor
  · apply (div_eq_iff hrNext.ne').2
    simpa only [mul_comm] using hbalance.symm
  · have hα : α * (ζ * r * Z 0 1) = rNext * Real.sin δ * Z.det := by
      rw [← mul_div_assoc] at htangent
      have ht := (eq_div_iff hZ.det_pos.ne').mp htangent
      nlinarith [ht]
    field_simp
    nlinarith [hα]

/-- For a positive definite matrix, positive off-diagonal, positive radii and gradient
multiplier, and an angle in (0, π), a positive search step exists exactly when the
radius ratio equals the cosine plus the slope times the sine. -/
theorem exists_positive_search_step_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hr : 0 < r) (hrNext : 0 < rNext) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (∃ α : ℝ, 0 < α ∧
      WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
        r • DFP.Polar.polarUnit θ) = (-α) •
          ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
            (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
            WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))) ↔
      r / rNext = Real.cos δ + (Z 1 1 / Z 0 1) * Real.sin δ := by
  constructor
  · rintro ⟨α, _, hsearch⟩
    have h := (search_determines_radius_and_step Z θ δ r rNext ζ α
      hZ hC hr hrNext hζ hsearch).1
    simpa only [DFP.Polar.radiusRatioOf_def, DFP.Polar.omegaOf_def] using h
  · intro hratio
    have hratio' : r / rNext = DFP.Polar.radiusRatioOf Z δ := by
      simpa only [DFP.Polar.radiusRatioOf_def, DFP.Polar.omegaOf_def] using hratio
    have hbalance : rNext * DFP.Polar.radiusRatioOf Z δ = r := by
      rw [← hratio']
      field_simp
    have hW : 0 < DFP.Polar.radiusRatioOf Z δ := by
      rw [← hratio']
      exact div_pos hr hrNext
    obtain ⟨hpositive, hsearch⟩ := positive_search_step Z θ δ r rNext ζ
      hZ hC hζ (Real.sin_pos_of_pos_of_lt_pi hδ hδπ) hW hbalance
    exact ⟨_, hpositive, hsearch⟩

end DFP.Polar.PhysicalRealization
