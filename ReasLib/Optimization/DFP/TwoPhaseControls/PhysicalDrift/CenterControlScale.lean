/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterTelescoping
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
import Mathlib.Tactic.Ring

/-!
# Control-scale factorization of center displacement

In an orthogonal intermediate frame, the two gradient updates express the
full center displacement as the control scale times a sum of coordinate
exchanges. The first exchange has weight minus one, and the second has
weight two and is transported back to the incoming frame. Factoring a
common radius out of the leg displacements yields the scaled center
bracket and its first-coordinate identity for raw observable steps.
-/

public section

noncomputable section

open scoped Matrix

namespace DFP.TwoLeg.Mixed

/-- For the two phase controls in an orthogonal intermediate frame, the center displacement
factors as the signed control scale times a sum of coordinate exchanges. -/
theorem centerDisplacement_eq_controlScale_smul
    (b : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ g₁ g₂ s₀ s₁ : Fin 2 → ℝ)
    (horth : F * F.transpose = 1)
    (hfirst : g₁ = g₀ + (TwoPhaseControls.first b).matrix *ᵥ s₀)
    (hsecond : g₂ = F.transpose *ᵥ g₁ +
      (TwoPhaseControls.second b).matrix *ᵥ s₁) :
    WithLp.toLp 2 s₀ + WithLp.toLp 2 (F *ᵥ s₁) -
        (WithLp.toLp 2 (F *ᵥ g₂) - WithLp.toLp 2 g₀) =
      b • (WithLp.toLp 2 ![-s₀ 1, -s₀ 0] +
        WithLp.toLp 2 (F *ᵥ ![2 * s₁ 1, 2 * s₁ 0])) := by
  have hweighted := centerDisplacement_eq_controlDefects F
    (TwoPhaseControls.first b).matrix (TwoPhaseControls.second b).matrix
    g₀ g₁ g₂ s₀ s₁ horth hfirst hsecond
  have hvec₀ : ![-b * s₀ 1, -b * s₀ 0] =
      b • ![-s₀ 1, -s₀ 0] := by
    funext i
    fin_cases i
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]
  have hvec₁ : ![2 * b * s₁ 1, 2 * b * s₁ 0] =
      b • ![2 * s₁ 1, 2 * s₁ 0] := by
    funext i
    fin_cases i
    all_goals simp [Pi.smul_apply, smul_eq_mul] <;> ring
  rw [hweighted, TwoPhaseControls.first_defect, TwoPhaseControls.second_defect,
    hvec₀, hvec₁]
  simp only [Matrix.mulVec_smul, WithLp.toLp_smul, smul_add]

/-- For two raw observable steps with the second gradient initialized in the transported
first-leg frame, the center displacement factors by the signed control scale. -/
theorem rawObservableStep_centerDisplacement_eq_controlScale_smul
    (b : ℝ) (F H₀ H₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ : Fin 2 → ℝ) (horth : F * F.transpose = 1) :
    let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first b)
    let g₁ := F.transpose *ᵥ firstStep.2.1
    let secondStep := rawObservableStep H₁ g₁ (TwoPhaseControls.second b)
    WithLp.toLp 2 firstStep.2.2 + WithLp.toLp 2 (F *ᵥ secondStep.2.2) -
        (WithLp.toLp 2 (F *ᵥ secondStep.2.1) - WithLp.toLp 2 g₀) =
      b • (WithLp.toLp 2 ![-firstStep.2.2 1, -firstStep.2.2 0] +
        WithLp.toLp 2 (F *ᵥ ![2 * secondStep.2.2 1, 2 * secondStep.2.2 0])) := by
  let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first b)
  let g₁ := F.transpose *ᵥ firstStep.2.1
  let secondStep := rawObservableStep H₁ g₁ (TwoPhaseControls.second b)
  have hfirstRaw := rawObservableStep_gradient_update H₀ g₀
    (TwoPhaseControls.first b)
  have hsecondRaw := rawObservableStep_gradient_update H₁ g₁
    (TwoPhaseControls.second b)
  have hfirst : firstStep.2.1 = g₀ +
      (TwoPhaseControls.first b).matrix *ᵥ firstStep.2.2 := by
    simpa [firstStep] using hfirstRaw
  have hsecond : secondStep.2.1 = F.transpose *ᵥ firstStep.2.1 +
      (TwoPhaseControls.second b).matrix *ᵥ secondStep.2.2 := by
    simpa [secondStep, g₁, firstStep] using hsecondRaw
  exact centerDisplacement_eq_controlScale_smul b F g₀ firstStep.2.1
    secondStep.2.1 firstStep.2.2 secondStep.2.2 horth hfirst hsecond

/-- The normalized planar center bracket sums the negative coordinate exchange of the first
displacement and twice the coordinate exchange of the second displacement transported by `F`. -/
@[expose]
def weightedCenterBracket
    (F : Matrix (Fin 2) (Fin 2) ℝ)
    (u₀ u₁ : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u₀ 1, -u₀ 0] +
    WithLp.toLp 2 (F *ᵥ ![2 * u₁ 1, 2 * u₁ 0])

/-- For the two phase-control gradient updates in an orthogonal intermediate frame, leg
displacements with common radius `r` give the normalized center bracket scaled by `b * r`. -/
theorem centerDisplacement_eq_scaledBracket
    (b r : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ g₁ g₂ s₀ s₁ u₀ u₁ : Fin 2 → ℝ)
    (horth : F * F.transpose = 1)
    (hfirst : g₁ = g₀ + (TwoPhaseControls.first b).matrix *ᵥ s₀)
    (hsecond : g₂ = F.transpose *ᵥ g₁ +
      (TwoPhaseControls.second b).matrix *ᵥ s₁)
    (hs₀ : s₀ = r • u₀)
    (hs₁ : s₁ = r • u₁) :
    WithLp.toLp 2 s₀ + WithLp.toLp 2 (F *ᵥ s₁) -
        (WithLp.toLp 2 (F *ᵥ g₂) - WithLp.toLp 2 g₀) =
      (b * r) • weightedCenterBracket F u₀ u₁ := by
  have hcenter := centerDisplacement_eq_controlScale_smul b F g₀ g₁ g₂ s₀ s₁
    horth hfirst hsecond
  rw [hcenter, hs₀, hs₁]
  simp only [weightedCenterBracket, Pi.smul_apply, smul_eq_mul]
  have hvec₀ : ![-(r * u₀ 1), -(r * u₀ 0)] =
      r • ![-u₀ 1, -u₀ 0] := by
    funext i
    fin_cases i
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]
  have hvec₁ : ![2 * (r * u₁ 1), 2 * (r * u₁ 0)] =
      r • ![2 * u₁ 1, 2 * u₁ 0] := by
    funext i
    fin_cases i
    · simp [smul_eq_mul]
      ring
    · simp [smul_eq_mul]
      ring
  have hmul : F *ᵥ ![2 * (r * u₁ 1), 2 * (r * u₁ 0)] =
      r • (F *ᵥ ![2 * u₁ 1, 2 * u₁ 0]) := by
    rw [hvec₁, Matrix.mulVec_smul]
  have htoLp : WithLp.toLp 2 (F *ᵥ ![2 * (r * u₁ 1), 2 * (r * u₁ 0)]) =
      r • WithLp.toLp 2 (F *ᵥ ![2 * u₁ 1, 2 * u₁ 0]) := by
    rw [hmul, WithLp.toLp_smul]
  have htoLp₀ : WithLp.toLp 2 (r • ![-u₀ 1, -u₀ 0]) =
      r • WithLp.toLp 2 ![-u₀ 1, -u₀ 0] := by
    rw [WithLp.toLp_smul]
  rw [hvec₀, htoLp₀, htoLp]
  simp only [smul_add, smul_smul]

/-- For two raw observable steps in an orthogonal intermediate frame, the second step starts
from the transported first gradient. If both displacements have common radius `r`, the
center displacement is the normalized bracket scaled by `b * r`. -/
theorem rawObservableStep_centerDisplacement_eq_scaledBracket
    (b r : ℝ) (F H₀ H₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ u₀ u₁ : Fin 2 → ℝ) (horth : F * F.transpose = 1)
    (hs₀ : (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.2 = r • u₀)
    (hs₁ : (rawObservableStep H₁
      (F.transpose *ᵥ (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.1)
      (TwoPhaseControls.second b)).2.2 = r • u₁) :
    let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first b)
    let g₁ := F.transpose *ᵥ firstStep.2.1
    let secondStep := rawObservableStep H₁ g₁ (TwoPhaseControls.second b)
    WithLp.toLp 2 firstStep.2.2 + WithLp.toLp 2 (F *ᵥ secondStep.2.2) -
        (WithLp.toLp 2 (F *ᵥ secondStep.2.1) - WithLp.toLp 2 g₀) =
      (b * r) • weightedCenterBracket F u₀ u₁ := by
  let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first b)
  let g₁ := F.transpose *ᵥ firstStep.2.1
  let secondStep := rawObservableStep H₁ g₁ (TwoPhaseControls.second b)
  have hfirstRaw := rawObservableStep_gradient_update H₀ g₀
    (TwoPhaseControls.first b)
  have hsecondRaw := rawObservableStep_gradient_update H₁ g₁
    (TwoPhaseControls.second b)
  have hfirst : firstStep.2.1 = g₀ +
      (TwoPhaseControls.first b).matrix *ᵥ firstStep.2.2 := by
    simpa [firstStep] using hfirstRaw
  have hsecond : secondStep.2.1 = F.transpose *ᵥ firstStep.2.1 +
      (TwoPhaseControls.second b).matrix *ᵥ secondStep.2.2 := by
    simpa [secondStep, g₁, firstStep] using hsecondRaw
  have hs₀' : firstStep.2.2 = r • u₀ := by
    simpa [firstStep] using hs₀
  have hs₁' : secondStep.2.2 = r • u₁ := by
    simpa [secondStep, g₁, firstStep] using hs₁
  exact centerDisplacement_eq_scaledBracket b r F g₀ firstStep.2.1
    secondStep.2.1 firstStep.2.2 secondStep.2.2 u₀ u₁ horth hfirst hsecond hs₀' hs₁'

/-- For two raw observable steps with displacements scaled by a common radius in an orthogonal
intermediate frame, the first center coordinate is the first coordinate of the scaled bracket. -/
theorem rawObservableStep_centerDisplacement_coord_zero_eq_scaledBracket
    (b r : ℝ) (F H₀ H₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ u₀ u₁ : Fin 2 → ℝ) (horth : F * F.transpose = 1)
    (hs₀ : (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.2 = r • u₀)
    (hs₁ : (rawObservableStep H₁
      (F.transpose *ᵥ (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.1)
      (TwoPhaseControls.second b)).2.2 = r • u₁) :
    let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first b)
    let g₁ := F.transpose *ᵥ firstStep.2.1
    let secondStep := rawObservableStep H₁ g₁ (TwoPhaseControls.second b)
    (WithLp.toLp 2 firstStep.2.2 + WithLp.toLp 2 (F *ᵥ secondStep.2.2) -
        (WithLp.toLp 2 (F *ᵥ secondStep.2.1) - WithLp.toLp 2 g₀)) 0 =
      ((b * r) • weightedCenterBracket F u₀ u₁) 0 := by
  have hvector := rawObservableStep_centerDisplacement_eq_scaledBracket b r F H₀ H₁
    g₀ u₀ u₁ horth hs₀ hs₁
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hvector

/-- For two raw observable steps with displacements scaled by a common radius `r` in an
orthogonal intermediate frame, the first center coordinate is the bracket coordinate
multiplied by the real scalar `b * r`. -/
theorem rawObservableStep_centerDisplacement_coord_zero_eq_mul_scaledBracket
    (b r : ℝ) (F H₀ H₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ u₀ u₁ : Fin 2 → ℝ) (horth : F * F.transpose = 1)
    (hs₀ : (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.2 = r • u₀)
    (hs₁ : (rawObservableStep H₁
      (F.transpose *ᵥ (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.1)
      (TwoPhaseControls.second b)).2.2 = r • u₁) :
    let firstStep := rawObservableStep H₀ g₀ (TwoPhaseControls.first b)
    let g₁ := F.transpose *ᵥ firstStep.2.1
    let secondStep := rawObservableStep H₁ g₁ (TwoPhaseControls.second b)
    (WithLp.toLp 2 firstStep.2.2 + WithLp.toLp 2 (F *ᵥ secondStep.2.2) -
        (WithLp.toLp 2 (F *ᵥ secondStep.2.1) - WithLp.toLp 2 g₀)) 0 =
      (b * r) * (weightedCenterBracket F u₀ u₁) 0 := by
  have hvector := rawObservableStep_centerDisplacement_coord_zero_eq_scaledBracket
    b r F H₀ H₁ g₀ u₀ u₁ horth hs₀ hs₁
  have hscalar : ((b * r) • weightedCenterBracket F u₀ u₁) 0 =
      (b * r) * (weightedCenterBracket F u₀ u₁) 0 := by
    rfl
  exact hvector.trans hscalar

end DFP.TwoLeg.Mixed
