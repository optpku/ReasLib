/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterControlScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Raw frames and normalized center displacements

The raw evaluator applies two DFP steps and transports the metric and gradient
from the first step into its oriented eigenframe. The displacement identities
extract the signed radius from each step. A `CenterRaw.BracketCertificate`
packages those identities together with orthogonality of the intermediate frame.
It expresses the full center displacement as the normalized weighted bracket
scaled by the product of the control and the radius.
-/

public section

noncomputable section

open scoped EuclideanSpace Matrix

namespace DFP.TwoLeg.Mixed

namespace CenterRaw

/-- The initial metric used by the raw center evaluator. -/
@[expose]
def initialMetric (state : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![state.2.2 * state.2.1 * state.1 ^ 2, state.2.2]

/-- The initial raw gradient used by the center evaluator. -/
@[expose]
def initialGradient (state : ℝ × ℝ × ℝ) : Fin 2 → ℝ :=
  ![(1 : ℝ), state.2.1 * state.1]

/-- The first raw DFP step of the center evaluator. -/
@[expose]
def firstStep (b : ℝ) (state : ℝ × ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  rawObservableStep (initialMetric state) (initialGradient state)
    (TwoPhaseControls.first b)

/-- The oriented frame selected after the first raw step. -/
@[expose]
def firstFrame (b : ℝ) (state : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let step := firstStep b state
  OrientedEigenframe.frame (step.1 0 0) (step.1 0 1) (step.1 1 1)
    (WithLp.toLp 2 step.2.1)

/-- The second metric after transporting the first raw step. -/
@[expose]
def secondMetric (b : ℝ) (state : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (firstFrame b state).transpose * (firstStep b state).1 * firstFrame b state

/-- The second gradient in the first-step frame. -/
@[expose]
def secondGradient (b : ℝ) (state : ℝ × ℝ × ℝ) : Fin 2 → ℝ :=
  (firstFrame b state).transpose *ᵥ (firstStep b state).2.1

/-- The second raw DFP step of the center evaluator. -/
@[expose]
def secondStep (b : ℝ) (state : ℝ × ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  rawObservableStep (secondMetric b state) (secondGradient b state)
    (TwoPhaseControls.second b)

/-- The first normalized displacement vector in the raw chart. -/
@[expose]
def firstNormalizedDisplacement (b r p : ℝ) : Fin 2 → ℝ :=
  (-(2 / 3 : ℝ) * (p + 1) /
      (1 + 2 * b * r + r ^ 2)) • ![r, 1]

/-- The second normalized displacement vector in the raw chart. -/
@[expose]
def secondNormalizedDisplacement (b r L H Q U : ℝ) : Fin 2 → ℝ :=
  let β := r * L * Q * (r * L * Q - 2 * b * H * U) +
    H * U * (H * U - 2 * b * r * L * Q)
  (-(1 / 3 : ℝ) * (L * Q ^ 2 + H * U ^ 2) / β) •
    ![r * L * Q, H * U]

/-- On the punctured first raw chart, the first displacement
has the radius-scaled normalized direction used by the center bracket. -/
theorem firstDisplacement_eq_radius_smul
    (b r p h G : ℝ)
    (hden : h ^ 2 * p ^ 2 * G ^ 2 * r ^ 2 *
      (1 + 2 * b * r + r ^ 2) ≠ 0) :
    (rawObservableStep
      (Matrix.diagonal ![h * p * r ^ 2, h])
      (G • ![(1 : ℝ), p * r])
      (TwoPhaseControls.first b)).2.2 =
      G • (r • firstNormalizedDisplacement b r p) := by
  have hh : h ≠ 0 := by
    intro hh
    apply hden
    simp [hh]
  have hp : p ≠ 0 := by
    intro hp
    apply hden
    simp [hp]
  have hG : G ≠ 0 := by
    intro hG
    apply hden
    simp [hG]
  have hr : r ≠ 0 := by
    intro hr
    apply hden
    simp [hr]
  have hB : 1 + 2 * b * r + r ^ 2 ≠ 0 :=
    right_ne_zero_of_mul hden
  let g : Fin 2 → ℝ := G • ![(1 : ℝ), p * r]
  let v := Matrix.diagonal ![h * p * r ^ 2, h] *ᵥ g
  let B : ℝ := 1 + 2 * b * r + r ^ 2
  have hfactor : v ⬝ᵥ ((TwoPhaseControls.first b).matrix *ᵥ v) =
      h ^ 2 * p ^ 2 * G ^ 2 * r ^ 2 * B := by
    simp [v, g, B, TwoPhaseControls.first_matrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  change -(((TwoPhaseControls.first b).tau * (g ⬝ᵥ v) /
      (v ⬝ᵥ ((TwoPhaseControls.first b).matrix *ᵥ v))) • v) =
    G • (r • ((-(2 / 3 : ℝ) * (p + 1) / B) • ![r, 1]))
  rw [hfactor, TwoPhaseControls.first_tau]
  have hB' : B ≠ 0 := hB
  ext i
  fin_cases i <;>
    simp [v, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hh, hp, hG, hr, hB'] <;> ring

/-- On the punctured second raw chart, the second displacement
has the radius-scaled normalized direction determined by the incoming factors. -/
theorem secondDisplacement_eq_radius_smul
    (b r L H Q U G : ℝ)
    (hden : G ^ 2 * r ^ 2 *
      (r * L * Q * (r * L * Q - 2 * b * H * U) +
        H * U * (H * U - 2 * b * r * L * Q)) ≠ 0) :
    (rawObservableStep
      (Matrix.diagonal ![r ^ 2 * L, H])
      (G • ![Q, r * U])
      (TwoPhaseControls.second b)).2.2 =
      G • (r • secondNormalizedDisplacement b r L H Q U) := by
  have hG : G ≠ 0 := by
    intro hG
    apply hden
    simp [hG]
  have hr : r ≠ 0 := by
    intro hr
    apply hden
    simp [hr]
  let β : ℝ :=
    r * L * Q * (r * L * Q - 2 * b * H * U) +
      H * U * (H * U - 2 * b * r * L * Q)
  have houter : G ^ 2 * r ^ 2 * β ≠ 0 := by
    simpa only [β] using hden
  have hβ : β ≠ 0 := by
    intro hβ
    apply houter
    simp [hβ]
  let g : Fin 2 → ℝ := G • ![Q, r * U]
  let v := Matrix.diagonal ![r ^ 2 * L, H] *ᵥ g
  have hfactor : v ⬝ᵥ ((TwoPhaseControls.second b).matrix *ᵥ v) =
      G ^ 2 * r ^ 2 * β := by
    simp [v, g, β, TwoPhaseControls.second_matrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  change -(((TwoPhaseControls.second b).tau * (g ⬝ᵥ v) /
      (v ⬝ᵥ ((TwoPhaseControls.second b).matrix *ᵥ v))) • v) =
    G • (r • ((-(1 / 3 : ℝ) * (L * Q ^ 2 + H * U ^ 2) / β) • ![r * L * Q, H * U]))
  rw [hfactor, TwoPhaseControls.second_tau]
  ext i
  fin_cases i <;>
    simp [v, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hG, hr, hβ]

/-- The first evaluator projection exposes the normalized
displacement used by a bracket certificate. -/
theorem firstStep_displacement_eq_radius_smul
    (b r p h : ℝ)
    (hden : h ^ 2 * p ^ 2 * r ^ 2 *
      (1 + 2 * b * r + r ^ 2) ≠ 0) :
    (firstStep b (r, p, h)).2.2 =
      r • firstNormalizedDisplacement b r p := by
  have hden' : h ^ 2 * p ^ 2 * (1 : ℝ) ^ 2 * r ^ 2 *
      (1 + 2 * b * r + r ^ 2) ≠ 0 := by
    simpa using hden
  have hraw := firstDisplacement_eq_radius_smul b r p h 1 hden'
  simpa [firstStep, initialMetric, initialGradient] using hraw

/-- The second evaluator projection exposes the normalized
displacement after a diagonal metric/gradient specification. -/
theorem secondStep_displacement_eq_radius_smul
    (b r L H Q U G : ℝ) (state : ℝ × ℝ × ℝ)
    (hmetric : secondMetric b state = Matrix.diagonal ![r ^ 2 * L, H])
    (hgradient : secondGradient b state = G • ![Q, r * U])
    (hden : G ^ 2 * r ^ 2 *
      (r * L * Q * (r * L * Q - 2 * b * H * U) +
        H * U * (H * U - 2 * b * r * L * Q)) ≠ 0) :
    (secondStep b state).2.2 =
      G • (r • secondNormalizedDisplacement b r L H Q U) := by
  have hraw := secondDisplacement_eq_radius_smul b r L H Q U G hden
  simpa [secondStep, hmetric, hgradient, secondNormalizedDisplacement] using hraw

/-- Normalized raw displacements for two DFP legs, with orthogonality of the intermediate
frame and signed-radius scaling of both displacements. -/
structure BracketCertificate (b r : ℝ) (state : ℝ × ℝ × ℝ) where
  /-- Normalized first-leg displacement coordinates. -/
  firstNormalized : Fin 2 → ℝ
  /-- Normalized second-leg displacement coordinates. -/
  secondNormalized : Fin 2 → ℝ
  /-- Orthogonality of the intermediate raw frame. -/
  frame_orthogonal : firstFrame b state * (firstFrame b state).transpose = 1
  /-- First raw displacement equals its signed radius scale. -/
  first_displacement : (firstStep b state).2.2 = r • firstNormalized
  /-- Second raw displacement equals its signed radius scale. -/
  second_displacement : (secondStep b state).2.2 = r • secondNormalized

/-- The normalized center bracket carried by a raw-frame
certificate. -/
@[expose]
def BracketCertificate.bracket {b r : ℝ} {state : ℝ × ℝ × ℝ}
    (certificate : BracketCertificate b r state) : EuclideanSpace ℝ (Fin 2) :=
  weightedCenterBracket (firstFrame b state)
    certificate.firstNormalized certificate.secondNormalized

end CenterRaw

/-- A raw bracket certificate determines the full physical center displacement as the
normalized weighted bracket scaled by the product of the control and the radius. -/
theorem CenterRaw.BracketCertificate.fullCenterDisplacement_eq_smul_bracket
    {b r : ℝ} {state : ℝ × ℝ × ℝ}
    (certificate : CenterRaw.BracketCertificate b r state) :
    (observableMap b state).fullCenterDisplacement =
      (b * r) • certificate.bracket := by
  let H₀ := CenterRaw.initialMetric state
  let g₀ := CenterRaw.initialGradient state
  let F := CenterRaw.firstFrame b state
  let H₁ := CenterRaw.secondMetric b state
  let firstStep := CenterRaw.firstStep b state
  let secondStep := CenterRaw.secondStep b state
  have hobs := observableMap_fullCenterDisplacement_eq_rawSteps b state
  have hfirst :
      (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.2 =
        r • certificate.firstNormalized := by
    simpa [CenterRaw.firstStep, CenterRaw.initialMetric, CenterRaw.initialGradient,
      H₀, g₀, firstStep] using certificate.first_displacement
  have hsecond :
      (rawObservableStep H₁
        (F.transpose *ᵥ (rawObservableStep H₀ g₀ (TwoPhaseControls.first b)).2.1)
        (TwoPhaseControls.second b)).2.2 =
        r • certificate.secondNormalized := by
    simpa [CenterRaw.secondStep, CenterRaw.secondMetric, CenterRaw.secondGradient,
      CenterRaw.firstStep, CenterRaw.initialMetric, CenterRaw.initialGradient,
      H₀, g₀, F, H₁, firstStep, secondStep] using certificate.second_displacement
  have hraw := rawObservableStep_centerDisplacement_eq_scaledBracket
    b r F H₀ H₁ g₀ certificate.firstNormalized certificate.secondNormalized
    certificate.frame_orthogonal hfirst hsecond
  simpa [CenterRaw.BracketCertificate.bracket, CenterRaw.firstFrame,
    CenterRaw.secondMetric, CenterRaw.secondGradient, CenterRaw.firstStep,
    CenterRaw.secondStep, CenterRaw.initialMetric, CenterRaw.initialGradient,
    H₀, g₀, F, H₁, firstStep, secondStep] using hobs.trans hraw

/-- With a raw-frame certificate, the first coordinate of the full-center displacement equals
the normalized weighted bracket coordinate scaled by the control times the radius. -/
theorem CenterRaw.BracketCertificate.fullCenterDisplacement_coord_zero_eq_mul_bracket
    {b r : ℝ} {state : ℝ × ℝ × ℝ}
    (certificate : CenterRaw.BracketCertificate b r state) :
    (observableMap b state).fullCenterDisplacement 0 =
      (b * r) * certificate.bracket 0 := by
  simpa only [PiLp.smul_apply, smul_eq_mul] using
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      certificate.fullCenterDisplacement_eq_smul_bracket

end DFP.TwoLeg.Mixed
