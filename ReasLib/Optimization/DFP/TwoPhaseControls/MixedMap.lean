/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.OrientedEigenframe
public import ReasLib.Optimization.DFP.InverseUpdate
public import ReasLib.Optimization.DFP.SpectralRecovery
public import ReasLib.Optimization.DFP.TwoPhaseControls
public import ReasLib.Optimization.DFP.TwoPhaseControls.Observables
public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap
import all ReasLib.LinearAlgebra.Matrix.OrientedEigenframe
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2
import all ReasLib.Optimization.DFP.AbstractSecantStep
import all ReasLib.Optimization.DFP.InverseUpdate
import all ReasLib.Optimization.DFP.SpectralRecovery
import all ReasLib.Optimization.DFP.TwoPhaseControls
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.StateMap

/-!
# Two-leg DFP maps with independent control scale and radius

The mixed state and observable maps apply two inverse-form DFP steps
with signed control scale `b` and incoming radius `r`. The canonical
input uses shape `2 + P * b * r` and high scale `1 + J * b * r`.
The observable map includes the normalized amplitude, relative-frame
angle, and the full center displacement obtained from the two steps.

At the zero-radius base state both raw steps are stationary, and the
mixed state map fixes the base state. Near that state, specializing the
two scales to the fixed-scale relation recovers the canonical two-leg
state and observable maps.
-/

public section

noncomputable section

open Filter
open scoped EuclideanSpace Matrix Topology

namespace DFP.TwoLeg.Mixed

/-- One inverse-form DFP step together with its updated gradient and displacement. -/
@[expose]
def rawObservableStep (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) :
    Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let v := H *ᵥ g
  let α := control.tau * (g ⬝ᵥ v) / (v ⬝ᵥ (control.matrix *ᵥ v))
  let s := -(α • v)
  let y := control.matrix *ᵥ s
  (Matrix.inverseDFPUpdate H s y, g + y, s)

/-- A raw observable step updates the gradient by adding its control matrix applied
to the recorded displacement. -/
theorem rawObservableStep_gradient_update
    (H : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) :
    (rawObservableStep H g control).2.1 =
      g + control.matrix *ᵥ (rawObservableStep H g control).2.2 := by
  unfold rawObservableStep
  rfl

/-- If the incoming metric annihilates the gradient, the raw DFP step leaves both
unchanged and has zero displacement. -/
theorem rawObservableStep_eq_of_mulVec_eq_zero
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) (hzero : H *ᵥ g = 0) :
    rawObservableStep H g control = (H, g, 0) := by
  unfold rawObservableStep
  rw [hzero]
  simp [Matrix.inverseDFPUpdate_def]

/-- A diagonal metric with zero low entry and arbitrary second entry gives a stationary
raw DFP step on the canonical low gradient for every control. -/
theorem rawObservableStep_zeroRadius_diagonal (d : ℝ) (control : PlanarDFPControl) :
    rawObservableStep (Matrix.diagonal ![(0 : ℝ), d]) ![(1 : ℝ), 0] control =
      (Matrix.diagonal ![(0 : ℝ), d], ![(1 : ℝ), 0], 0) := by
  apply rawObservableStep_eq_of_mulVec_eq_zero
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At zero radius the reference metric with diagonal entries zero and one annihilates
the canonical low gradient, so every controlled raw DFP step is stationary. -/
theorem rawObservableStep_zeroRadius_base (control : PlanarDFPControl) :
    rawObservableStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control =
      (Matrix.diagonal ![(0 : ℝ), 1], ![(1 : ℝ), 0], 0) := by
  exact rawObservableStep_zeroRadius_diagonal 1 control

/-- Substituting zero radius in the scaled diagonal metric and gradient gives a
stationary raw DFP step for every choice of scaling parameters and control. -/
theorem rawObservableStep_zeroRadius_scaled
    (a d p : ℝ) (control : PlanarDFPControl) :
    rawObservableStep (Matrix.diagonal ![a * (0 : ℝ) ^ 2, d]) ![(1 : ℝ), p * 0] control =
      (Matrix.diagonal ![(0 : ℝ), d], ![(1 : ℝ), 0], 0) := by
  have hH : Matrix.diagonal ![a * (0 : ℝ) ^ 2, d] =
      Matrix.diagonal ![(0 : ℝ), d] := by
    congr 1
    norm_num
  have hg : ![(1 : ℝ), p * 0] = ![(1 : ℝ), 0] := by
    congr 1
    norm_num
  rw [hH, hg]
  exact rawObservableStep_zeroRadius_diagonal d control

/-- Conjugating the input metric and transforming the input gradient by the identity
leaves the raw DFP metric, gradient, and displacement tuple unchanged. -/
theorem rawObservableStep_identity_conjugation
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) :
    rawObservableStep ((1 : Matrix (Fin 2) (Fin 2) ℝ).transpose * H * 1)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).transpose *ᵥ g) control =
      rawObservableStep H g control := by
  simp

/-- At the diagonal zero-radius reference point, the canonical low vector has positive
inner product with the gradient, and the gradient-oriented eigenframe is the identity. -/
theorem orientedEigenframe_zeroRadius_frame :
    OrientedEigenframe.frame 0 0 1
      (WithLp.toLp 2 (!₂[(1 : ℝ), 0])) = 1 := by
  unfold OrientedEigenframe.frame OrientedEigenframe.lowVector
  have hinner :
      0 < inner ℝ (RealSymmetric2.lowVector 0 0 1)
        (WithLp.toLp 2 (!₂[(1 : ℝ), 0])) := by
    rw [RealSymmetric2.lowVector_diag]
    norm_num [PiLp.inner_apply]
  rw [if_pos hinner]
  exact RealSymmetric2.frame_diag

/-- The frame oriented by the gradient after a raw DFP step from the zero-radius
reference state is the identity. -/
theorem rawObservableStep_zeroRadius_frame (control : PlanarDFPControl) :
    OrientedEigenframe.frame
        ((rawObservableStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).1 0 0)
        ((rawObservableStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).1 0 1)
        ((rawObservableStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).1 1 1)
        (WithLp.toLp 2
          (rawObservableStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).2.1) = 1 := by
  rw [rawObservableStep_zeroRadius_base]
  exact orientedEigenframe_zeroRadius_frame

/-- At the scaled zero-radius input with second diagonal entry one, the frame oriented
by the updated gradient is the identity for all scaling parameters and controls. -/
theorem rawObservableStep_zeroRadius_scaled_frame
    (a p : ℝ) (control : PlanarDFPControl) :
    OrientedEigenframe.frame
        ((rawObservableStep
          (Matrix.diagonal ![a * (0 : ℝ) ^ 2, 1]) ![(1 : ℝ), p * 0] control).1 0 0)
        ((rawObservableStep
          (Matrix.diagonal ![a * (0 : ℝ) ^ 2, 1]) ![(1 : ℝ), p * 0] control).1 0 1)
        ((rawObservableStep
          (Matrix.diagonal ![a * (0 : ℝ) ^ 2, 1]) ![(1 : ℝ), p * 0] control).1 1 1)
        (WithLp.toLp 2
          (rawObservableStep
            (Matrix.diagonal ![a * (0 : ℝ) ^ 2, 1]) ![(1 : ℝ), p * 0] control).2.1) = 1 := by
  rw [rawObservableStep_zeroRadius_scaled]
  exact orientedEigenframe_zeroRadius_frame

/-- One inverse-form DFP step, computed directly from a metric, gradient, and planar
control. -/
private def rawStep (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) :=
  let step := rawObservableStep H g control
  (step.1, step.2.1)

/-- Evaluate every normalized two-leg observable with independent control scale `b`
and canonical-state radius `r`. -/
@[expose]
def observableMap (b : ℝ) (state : ℝ × ℝ × ℝ) : CompleteTwoLegObservables :=
  let r := state.1
  let p := state.2.1
  let h := state.2.2
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h * p * r ^ 2, h]
  let g₀Raw : Fin 2 → ℝ := ![(1 : ℝ), p * r]
  let firstStep := rawObservableStep H₀ g₀Raw (TwoPhaseControls.first b)
  let F₁ := OrientedEigenframe.frame
    (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
    (WithLp.toLp 2 firstStep.2.1)
  let H₁ := F₁.transpose * firstStep.1 * F₁
  let g₁Raw := F₁.transpose *ᵥ firstStep.2.1
  let secondStep := rawObservableStep H₁ g₁Raw (TwoPhaseControls.second b)
  let F₂ := OrientedEigenframe.frame
    (secondStep.1 0 0) (secondStep.1 0 1) (secondStep.1 1 1)
    (WithLp.toLp 2 secondStep.2.1)
  let g₂Frame := F₂.transpose *ᵥ secondStep.2.1
  let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 firstStep.2.2
  let s₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (F₁ *ᵥ secondStep.2.2)
  let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 g₀Raw
  let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 firstStep.2.1
  let g₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (F₁ *ᵥ secondStep.2.1)
  { amplitudeRatio := g₂Frame 0
    frameAngleIncrement := EuclideanPlane.SignedAngle.coordinate (F₁ * F₂)
    halfCenterDisplacement := s₀ - (g₁ - g₀)
    fullCenterDisplacement := s₀ + s₁ - (g₂ - g₀)
    firstEndpointAngleIncrement := EuclideanPlane.orientation.oangle g₀ g₁
    secondEndpointAngleIncrement := EuclideanPlane.orientation.oangle g₁ g₂
    firstStepNorm := ‖s₀‖
    secondStepNorm := ‖s₁‖
    initialGradientNorm := ‖g₀‖
    intermediateGradientNorm := ‖g₁‖
    finalGradientNorm := ‖g₂‖ }

/-- At independent control scale `b` and state radius `r`, the full-center
displacement is the sum of the two raw step displacements minus the total
gradient change, expressed in the incoming frame. -/
theorem observableMap_fullCenterDisplacement_eq_rawSteps
    (b : ℝ) (state : ℝ × ℝ × ℝ) :
    let r := state.1
    let p := state.2.1
    let h := state.2.2
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![h * p * r ^ 2, h]
    let g₀Raw : Fin 2 → ℝ := ![(1 : ℝ), p * r]
    let firstStep := rawObservableStep H₀ g₀Raw (TwoPhaseControls.first b)
    let F₁ := OrientedEigenframe.frame
      (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
      (WithLp.toLp 2 firstStep.2.1)
    let H₁ := F₁.transpose * firstStep.1 * F₁
    let g₁Raw := F₁.transpose *ᵥ firstStep.2.1
    let secondStep := rawObservableStep H₁ g₁Raw (TwoPhaseControls.second b)
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 firstStep.2.2
    let s₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (F₁ *ᵥ secondStep.2.2)
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 g₀Raw
    let g₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (F₁ *ᵥ secondStep.2.1)
    (observableMap b state).fullCenterDisplacement =
      s₀ + s₁ - (g₂ - g₀) := by
  rfl


/-- The first coordinate of the full-center displacement is the evaluation
at coordinate zero of the raw two-step displacement minus the total gradient
change in the incoming frame. -/
theorem observableMap_fullCenterDisplacement_coord_zero_eq_rawSteps
    (b : ℝ) (state : ℝ × ℝ × ℝ) :
    let r := state.1
    let p := state.2.1
    let h := state.2.2
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![h * p * r ^ 2, h]
    let g₀Raw : Fin 2 → ℝ := ![(1 : ℝ), p * r]
    let firstStep := rawObservableStep H₀ g₀Raw (TwoPhaseControls.first b)
    let F₁ := OrientedEigenframe.frame
      (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
      (WithLp.toLp 2 firstStep.2.1)
    let H₁ := F₁.transpose * firstStep.1 * F₁
    let g₁Raw := F₁.transpose *ᵥ firstStep.2.1
    let secondStep := rawObservableStep H₁ g₁Raw (TwoPhaseControls.second b)
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 firstStep.2.2
    let s₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (F₁ *ᵥ secondStep.2.2)
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 g₀Raw
    let g₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (F₁ *ᵥ secondStep.2.1)
    (observableMap b state).fullCenterDisplacement 0 =
      (s₀ + s₁ - (g₂ - g₀)) 0 := by
  have hcenter := observableMap_fullCenterDisplacement_eq_rawSteps b state
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hcenter

/-- The normalized amplitude ratio, relative-frame angle, and full-center displacement
used to compute the mixed physical drift. -/
@[expose]
def observableMap_projectionData (b : ℝ) (state : ℝ × ℝ × ℝ) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin 2) :=
  let observable := observableMap b state
  (observable.amplitudeRatio, observable.frameAngleIncrement,
    observable.fullCenterDisplacement)

/-- The projection tuple is exactly the corresponding fields of `observableMap`. -/
lemma observableMap_projectionData_eq_fields (b : ℝ) (state : ℝ × ℝ × ℝ) :
    observableMap_projectionData b state =
      ((observableMap b state).amplitudeRatio,
        (observableMap b state).frameAngleIncrement,
        (observableMap b state).fullCenterDisplacement) := by
  rfl

/-- At the canonical zero-radius state `(0, 2, 1)`, both raw DFP steps are
stationary and both oriented frames are the identity. For every control scale
`b`, the amplitude ratio is one, the frame angle increment is zero, and the
full center displacement is zero. -/
theorem observableMap_projections_zeroRadius (b : ℝ) :
    ((observableMap b (0, 2, 1)).amplitudeRatio,
      (observableMap b (0, 2, 1)).frameAngleIncrement,
      (observableMap b (0, 2, 1)).fullCenterDisplacement) = (1, 0, 0) := by
  dsimp [observableMap]
  norm_num
  have hstep₁ :
      rawObservableStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0]
          (TwoPhaseControls.first b) =
        (Matrix.diagonal ![(0 : ℝ), 1], ![(1 : ℝ), 0], 0) := by
    exact rawObservableStep_zeroRadius_base (TwoPhaseControls.first b)
  simp_rw [hstep₁]
  have hframe₁ :
      OrientedEigenframe.frame
          ((Matrix.diagonal ![(0 : ℝ), 1]) 0 0)
          ((Matrix.diagonal ![(0 : ℝ), 1]) 0 1)
          ((Matrix.diagonal ![(0 : ℝ), 1]) 1 1)
          (WithLp.toLp 2 ![(1 : ℝ), 0]) = 1 := by
    simpa [Matrix.diagonal_apply, Fin.isValue] using orientedEigenframe_zeroRadius_frame
  simp_rw [hframe₁]
  have hstep₂ :
      rawObservableStep
          ((1 : Matrix (Fin 2) (Fin 2) ℝ).transpose *
            Matrix.diagonal ![(0 : ℝ), 1] * 1)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ).transpose *ᵥ ![(1 : ℝ), 0])
          (TwoPhaseControls.second b) =
        (Matrix.diagonal ![(0 : ℝ), 1], ![(1 : ℝ), 0], 0) := by
    rw [rawObservableStep_identity_conjugation]
    exact rawObservableStep_zeroRadius_base (TwoPhaseControls.second b)
  simp_rw [hstep₂, hframe₁]
  simp [EuclideanPlane.SignedAngle.coordinate_one]

/-- The mixed amplitude ratio takes the removable value one at `(0, 2, 1)`
for every control scale `b`. -/
theorem observableMap_amplitudeRatio_zeroRadius (b : ℝ) :
    (observableMap b (0, 2, 1)).amplitudeRatio = 1 :=
  congrArg Prod.fst (observableMap_projections_zeroRadius b)

/-- The full mixed center displacement vanishes at the stationary zero-radius
state `(0, 2, 1)` for every control scale `b`. -/
theorem observableMap_fullCenterDisplacement_zeroRadius (b : ℝ) :
    (observableMap b (0, 2, 1)).fullCenterDisplacement = 0 :=
  congrArg (fun projections => projections.2.2) (observableMap_projections_zeroRadius b)

/-- The bounded mixed-parameter region with control coordinate `b` in `[-β, β]`
and coefficient pair `(P, J)` in the closed ball of radius `B`. -/
def parameterSet (β B : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (-β) β ×ˢ Metric.closedBall (0 : ℝ × ℝ) B

/-- The canonical input `(r, 2 + P * b * r, 1 + J * b * r)` associated to mixed
parameters `(b, P, J)`. -/
def input (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ × ℝ × ℝ :=
  (r, 2 + θ.2.1 * θ.1 * r, 1 + θ.2.2 * θ.1 * r)

/-- The exact two-leg canonical-state map with independent control scale `b` and
radius `r`, extended at the removable base radius by `(0, 2, 1)`. -/
def map (b : ℝ) (state : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := state.1
  let p := state.2.1
  let h := state.2.2
  if r = 0 then
    (0, 2, 1)
  else
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h * p * r ^ 2, h]
    let g₀ : Fin 2 → ℝ := ![(1 : ℝ), p * r]
    let firstStep := rawStep H₀ g₀ (TwoPhaseControls.first b)
    let firstFrame := OrientedEigenframe.frame
      (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
      (WithLp.toLp 2 firstStep.2)
    let H₁ := firstFrame.transpose * firstStep.1 * firstFrame
    let g₁ := firstFrame.transpose *ᵥ firstStep.2
    let secondStep := rawStep H₁ g₁ (TwoPhaseControls.second b)
    let secondFrame := OrientedEigenframe.frame
      (secondStep.1 0 0) (secondStep.1 0 1) (secondStep.1 1 1)
      (WithLp.toLp 2 secondStep.2)
    let g₂ := secondFrame.transpose *ᵥ secondStep.2
    let lambdaMinus := RealSymmetric2.low
      (secondStep.1 0 0) (secondStep.1 0 1) (secondStep.1 1 1)
    let lambdaPlus := RealSymmetric2.high
      (secondStep.1 0 0) (secondStep.1 0 1) (secondStep.1 1 1)
    (CycleBoundaryState.recoveryRadius lambdaMinus lambdaPlus (g₂ 0) (g₂ 1),
      CycleBoundaryState.recoveryShape lambdaMinus lambdaPlus (g₂ 0) (g₂ 1),
      lambdaPlus)

/-- Membership in the mixed parameter set separates into the control interval and
the coefficient ball. -/
theorem mem_parameterSet (θ : ℝ × ℝ × ℝ) (β B : ℝ) :
    θ ∈ parameterSet β B ↔
      θ.1 ∈ Set.Icc (-β) β ∧ θ.2 ∈ Metric.closedBall (0 : ℝ × ℝ) B := by
  rfl

/-- A fixed coefficient pair lies in the mixed parameter set for all sufficiently
small signed controls. -/
theorem eventually_mem_parameterSet {β B P J : ℝ}
    (hβ : 0 < β) (hz : dist (P, J) (0, 0) ≤ B) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (ε, P, J) ∈ parameterSet β B := by
  have habs_tendsto : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ => |ε|) 0 :=
      continuous_abs.continuousAt
    simpa [ContinuousAt] using hcont
  have hsmall : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| < β :=
    (habs_tendsto.eventually (Iio_mem_nhds hβ)).filter_mono inf_le_left
  filter_upwards [hsmall] with ε hε
  rw [mem_parameterSet]
  exact ⟨abs_le.mp hε.le, Metric.mem_closedBall.mpr hz⟩

/-- Evaluation of the mixed canonical input. -/
theorem input_apply (b P J r : ℝ) :
    input (b, P, J) r = (r, 2 + P * b * r, 1 + J * b * r) := by
  rfl

/-- Evaluating the mixed input on a parameter-radius pair gives the three canonical coordinates. -/
theorem input_apply_pair (z : (ℝ × ℝ × ℝ) × ℝ) :
    input z.1 z.2 =
      (z.2, 2 + z.1.2.1 * z.1.1 * z.2, 1 + z.1.2.2 * z.1.1 * z.2) := by
  exact input_apply z.1.1 z.1.2.1 z.1.2.2 z.2

/-- At zero control scale, the parameter corrections vanish and the canonical mixed
input is the base shape `(r, 2, 1)` at every radius `r`. -/
theorem input_eq_baseShape_of_zeroScale
    (θ : ℝ × ℝ × ℝ) (r : ℝ) (hθ : θ.1 = 0) :
    input θ r = (r, 2, 1) := by
  obtain ⟨b, P, J⟩ := θ
  change b = 0 at hθ
  simp [input_apply, hθ]

/-- The removable mixed map fixes the canonical base state for every control scale. -/
theorem map_zero (b : ℝ) : map b (0, 2, 1) = (0, 2, 1) := by
  simp [map]

/-- The gradient-oriented frame of the first leg output equals the canonical
first-leg frame when its low gradient coordinate is positive. -/
private lemma orientedFirstFrame_eq (x : ℝ × ℝ × ℝ)
    (hcoord : 0 < (DFP.FirstLeg.coordinates x.1 x.2.1 x.2.2).1) :
    OrientedEigenframe.frame
        (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 0 0)
        (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 0 1)
        (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 1 1)
        (WithLp.toLp 2 (DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2)) =
      DFP.FirstLeg.frame x.1 x.2.1 x.2.2 := by
  rw [OrientedEigenframe.frame]
  unfold OrientedEigenframe.lowVector
  split_ifs with hif
  · rfl
  · exfalso
    have hinner : inner ℝ
        (RealSymmetric2.lowVector
          (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 0 0)
          (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 0 1)
          (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 1 1))
        (WithLp.toLp 2 (DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2)) =
        (DFP.FirstLeg.coordinates x.1 x.2.1 x.2.2).1 := by
      simp [DFP.FirstLeg.coordinates, DFP.FirstLeg.frame,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        EuclideanPlane.frame, PiLp.inner_apply]
      ring
    apply (not_lt_of_ge (le_of_not_gt hif))
    rw [hinner]
    exact hcoord

/-- The gradient-oriented frame of the second leg output equals the canonical
second-leg frame when its low gradient coordinate is positive. -/
private lemma orientedSecondFrame_eq (x : ℝ × ℝ × ℝ)
    (hcoord : 0 < (DFP.SecondLeg.coordinates x.1 x.2.1 x.2.2).1) :
    OrientedEigenframe.frame
        (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 0 0)
        (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 0 1)
        (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 1 1)
        (WithLp.toLp 2 (DFP.SecondLeg.outputGradient x.1 x.2.1 x.2.2)) =
      DFP.SecondLeg.frame x.1 x.2.1 x.2.2 := by
  rw [OrientedEigenframe.frame]
  unfold OrientedEigenframe.lowVector
  split_ifs with hif
  · rfl
  · exfalso
    have hinner : inner ℝ
        (RealSymmetric2.lowVector
          (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 0 0)
          (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 0 1)
          (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 1 1))
        (WithLp.toLp 2 (DFP.SecondLeg.outputGradient x.1 x.2.1 x.2.2)) =
        (DFP.SecondLeg.coordinates x.1 x.2.1 x.2.2).1 := by
      simp [DFP.SecondLeg.coordinates, DFP.SecondLeg.frame,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        EuclideanPlane.frame, PiLp.inner_apply]
      ring
    apply (not_lt_of_ge (le_of_not_gt hif))
    rw [hinner]
    exact hcoord

/-- The first mixed control matrix is positive definite for signed scales
of absolute value less than `1 / 4`. -/
private lemma firstControl_pos (ε : ℝ) (hε : |ε| < (1 / 4 : ℝ)) :
    (TwoPhaseControls.first ε).matrix.PosDef := by
  rw [TwoPhaseControls.first_matrix]
  have hHermitian : (!![1, ε; ε, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hquadratic : ∀ x : Fin 2 → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (!![1, ε; ε, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x := by
    intro x hx
    have hleft : -(1 / 4 : ℝ) < ε := (abs_lt.mp hε).1
    have hright : ε < (1 / 4 : ℝ) := (abs_lt.mp hε).2
    have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      have hc : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hn
        apply hx
        funext i
        fin_cases i
        · exact not_ne_iff.mp (not_or.mp hn).1
        · exact not_ne_iff.mp (not_or.mp hn).2
      rcases hc with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_pos_of_ne_zero h1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hHermitian hquadratic

/-- The second mixed control matrix is positive definite for signed scales
of absolute value less than `1 / 4`. -/
private lemma secondControl_pos (ε : ℝ) (hε : |ε| < (1 / 4 : ℝ)) :
    (TwoPhaseControls.second ε).matrix.PosDef := by
  rw [TwoPhaseControls.second_matrix]
  have hHermitian :
      (!![1, -2 * ε; -2 * ε, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hquadratic : ∀ x : Fin 2 → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (!![1, -2 * ε; -2 * ε, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x := by
    intro x hx
    have hleft : -(1 / 4 : ℝ) < ε := (abs_lt.mp hε).1
    have hright : ε < (1 / 4 : ℝ) := (abs_lt.mp hε).2
    have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      have hc : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hn
        apply hx
        funext i
        fin_cases i
        · exact not_ne_iff.mp (not_or.mp hn).1
        · exact not_ne_iff.mp (not_or.mp hn).2
      rcases hc with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_pos_of_ne_zero h1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hHermitian hquadratic


/-- Away from zero signed scale and near the canonical base state, specializing the
independent radius to `ε ^ 2` agrees with the square of the signed-scale coordinate
of `DFP.TwoLeg.stateMap`. -/
theorem map_fixedScale :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      x.1 ≠ 0 →
        map x.1 (x.1 ^ 2, x.2.1, x.2.2) =
          ((DFP.TwoLeg.stateMap x).1 ^ 2,
          (DFP.TwoLeg.stateMap x).2.1, (DFP.TwoLeg.stateMap x).2.2) := by
  have hsmall : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), |x.1| < (1 / 4 : ℝ) := by
    have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ ↦ |x.1|) (0, 2, 1) :=
      continuousAt_fst.abs
    have hbase : (fun x : ℝ × ℝ × ℝ ↦ |x.1|) (0, 2, 1) < 1 / 4 := by
      norm_num
    exact hc.eventually (Iio_mem_nhds hbase)
  have hp : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), 0 < x.2.1 := by
    have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (0, 2, 1) :=
      continuousAt_fst.comp continuousAt_snd
    have hbase : (0 : ℝ) < 2 := by
      norm_num
    exact hc.eventually (Ioi_mem_nhds hbase)
  have hh : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), 0 < x.2.2 := by
    have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (0, 2, 1) :=
      continuousAt_snd.comp continuousAt_snd
    have hbase : (0 : ℝ) < 1 := by
      norm_num
    exact hc.eventually (Ioi_mem_nhds hbase)
  have hfirstcoord := DFP.FirstLeg.frameOriented
  have hsecondcoord := DFP.SecondLeg.frameOriented
  have hfac := DFP.FirstLeg.factorsAnalytic.continuousAt
  have hspectral := continuousAt_fst.comp hfac
  have hgradient := continuousAt_fst.comp (continuousAt_snd.comp hfac)
  have hL : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      0 < (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1 := by
    have hc : ContinuousAt
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) :=
      (continuousAt_fst.comp hspectral)
    have hbase : (DFP.FirstLeg.spectralFactors 0 2 1).1 = 2 := by
      simpa only [DFP.FirstLeg.factors] using
        congrArg (fun y ↦ y.1.1) DFP.FirstLeg.factorsBase
    apply hc.eventually
    have hbasePos : 0 < (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) := by
      change 0 < (DFP.FirstLeg.spectralFactors 0 2 1).1
      rw [hbase]
      norm_num
    exact Ioi_mem_nhds hbasePos
  have hH : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      0 < (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2 := by
    have hc : ContinuousAt
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2) (0, 2, 1) :=
      (continuousAt_snd.comp hspectral)
    have hbase : (DFP.FirstLeg.spectralFactors 0 2 1).2 = 1 := by
      simpa only [DFP.FirstLeg.factors] using
        congrArg (fun y ↦ y.1.2) DFP.FirstLeg.factorsBase
    apply hc.eventually
    have hbasePos : 0 < (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2) (0, 2, 1) := by
      change 0 < (DFP.FirstLeg.spectralFactors 0 2 1).2
      rw [hbase]
      norm_num
    exact Ioi_mem_nhds hbasePos
  have hQ : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      0 < (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1 := by
    have hc : ContinuousAt
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) :=
      (continuousAt_fst.comp hgradient)
    have hbase : (DFP.FirstLeg.gradientFactors 0 2 1).1 = 1 := by
      simpa only [DFP.FirstLeg.factors] using
        congrArg (fun y ↦ y.2.1.1) DFP.FirstLeg.factorsBase
    apply hc.eventually
    have hbasePos : 0 < (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) := by
      change 0 < (DFP.FirstLeg.gradientFactors 0 2 1).1
      rw [hbase]
      norm_num
    exact Ioi_mem_nhds hbasePos
  have hR : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      0 < (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1 := by
    have hfac2 := DFP.SecondLeg.factorsAnalytic.continuousAt
    have hcanPair := continuousAt_snd.comp (continuousAt_snd.comp hfac2)
    have hc : ContinuousAt
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) :=
      continuousAt_fst.comp hcanPair
    have hbase : (DFP.SecondLeg.canonicalFactors 0 2 1).1 = 1 := by
      simpa only [DFP.SecondLeg.factors] using
        congrArg (fun y ↦ y.2.2.1) DFP.SecondLeg.factorsBase
    apply hc.eventually
    have hbasePos : 0 < (fun x : ℝ × ℝ × ℝ ↦
        (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) := by
      change 0 < (DFP.SecondLeg.canonicalFactors 0 2 1).1
      rw [hbase]
      norm_num
    exact Ioi_mem_nhds hbasePos
  filter_upwards [hsmall, hp, hh, hfirstcoord, hsecondcoord, hL, hH, hQ,
    hR, DFP.FirstLeg.frameDiagonalization, DFP.FirstLeg.gradientFactorization,
    DFP.SecondLeg.frameDiagonalization, DFP.SecondLeg.gradientFactorization,
    DFP.SecondLeg.canonicalFactorization, DFP.SecondLeg.spectrumFactorization]
    with x hsmall hp hh hcoord1 hcoord2 hL hH hQ hR hdiag1 hgrad1 hdiag2 hgrad2 hcan hspectrum
  intro hx
  have hε4 : 0 < x.1 ^ 4 := by
    have hpow : x.1 ^ 4 = (x.1 ^ 2) ^ 2 := by
      ring
    rw [hpow]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 hx)
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![x.2.2 * x.2.1 * (x.1 ^ 2) ^ 2, x.2.2]
  let g₀ : Fin 2 → ℝ := ![(1 : ℝ), x.2.1 * x.1 ^ 2]
  have hH₀ : H₀.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · dsimp [H₀]
      have hε4' : 0 < (x.1 ^ 2) ^ 2 := by
        have hpow : (x.1 ^ 2) ^ 2 = x.1 ^ 4 := by
          ring
        rw [hpow]
        exact hε4
      exact mul_pos (mul_pos hh hp) hε4'
    · dsimp [H₀]
      exact hh
  have hA₀ : (TwoPhaseControls.first x.1).matrix.PosDef :=
    firstControl_pos x.1 hsmall
  have hτ₀ : 0 < (TwoPhaseControls.first x.1).tau :=
    TwoPhaseControls.tau_pos x.1 0
  have hg₀ : g₀ ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun q : Fin 2 → ℝ => q 0) hz
    simp [g₀] at hz0
  let z₀ := DFP.AbstractSecantStep.ofMatrices H₀ g₀
    (TwoPhaseControls.first x.1).matrix (TwoPhaseControls.first x.1).tau
    hH₀ hA₀ hτ₀ hg₀
  have hraw₀ : rawStep H₀ g₀ (TwoPhaseControls.first x.1) =
      (z₀.nextInverseHessian, z₀.nextGradient) := by
    rfl
  have hz₀ : (z₀.nextInverseHessian, z₀.nextGradient) =
      (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2,
        DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2) := by
    have hHspec : z₀.inverseHessian = Matrix.diagonal
        ![x.2.2 * x.2.1 * x.1 ^ 4, x.2.2] := by
      change H₀ = _
      dsimp [H₀]
      congr 2
      ring
    have hgspec : z₀.gradient = (1 : ℝ) • ![(1 : ℝ), x.2.1 * x.1 ^ 2] := by
      change g₀ = _
      simp [g₀]
    have hAspec : z₀.secantMatrix = (TwoPhaseControls.first x.1).matrix := by
      rfl
    have hτspec : z₀.tau = (TwoPhaseControls.first x.1).tau := by
      rfl
    have hout := DFP.FirstLeg.outputEqStep z₀ x.1 x.2.1 x.2.2 1
      hHspec hgspec hAspec hτspec
    simpa using hout
  have hfirstRaw : rawStep H₀ g₀ (TwoPhaseControls.first x.1) =
      (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2,
        DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2) := by
    rw [hraw₀, hz₀]
  have hframe₁ : OrientedEigenframe.frame
      (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 0 0)
      (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 0 1)
      (DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 1 1)
      (WithLp.toLp 2 (DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2)) =
      DFP.FirstLeg.frame x.1 x.2.1 x.2.2 :=
    orientedFirstFrame_eq x hcoord1
  have hdiag₁ := hdiag1
  have hgrad₁ : (DFP.FirstLeg.frame x.1 x.2.1 x.2.2).transpose *ᵥ
      (DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2) =
      ![(DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1,
        x.1 ^ 2 * (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2] := by
    simpa using hgrad1 1
  let H₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal
      ![x.1 ^ 4 * (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1,
        (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2]
  let g₁ : Fin 2 → ℝ := ![(DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1,
      x.1 ^ 2 * (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2]
  have hH₁ : H₁.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · dsimp [H₁]
      exact mul_pos hε4 hL
    · dsimp [H₁]
      exact hH
  have hA₁ : (TwoPhaseControls.second x.1).matrix.PosDef :=
    secondControl_pos x.1 hsmall
  have hτ₁ : 0 < (TwoPhaseControls.second x.1).tau :=
    TwoPhaseControls.tau_pos x.1 1
  have hg₁ : g₁ ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun q : Fin 2 → ℝ => q 0) hz
    have hz0' : (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1 = 0 := by
      simpa [g₁] using hz0
    exact (ne_of_gt hQ) hz0'
  let z₁ := DFP.AbstractSecantStep.ofMatrices H₁ g₁
    (TwoPhaseControls.second x.1).matrix (TwoPhaseControls.second x.1).tau
    hH₁ hA₁ hτ₁ hg₁
  have hraw₁ :
      (DFP.FirstLeg.frame x.1 x.2.1 x.2.2).transpose *
          DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 *
          DFP.FirstLeg.frame x.1 x.2.1 x.2.2 = H₁ := by
    simpa [H₁] using hdiag₁
  have hrawg₁ :
      (DFP.FirstLeg.frame x.1 x.2.1 x.2.2).transpose *ᵥ
          DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2 = g₁ := by
    simpa [g₁] using hgrad₁
  have hrawSecond :
      rawStep
          ((DFP.FirstLeg.frame x.1 x.2.1 x.2.2).transpose *
            DFP.FirstLeg.outputMetric x.1 x.2.1 x.2.2 *
            DFP.FirstLeg.frame x.1 x.2.1 x.2.2)
          ((DFP.FirstLeg.frame x.1 x.2.1 x.2.2).transpose *ᵥ
            DFP.FirstLeg.outputGradient x.1 x.2.1 x.2.2)
          (TwoPhaseControls.second x.1) =
        (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2,
          DFP.SecondLeg.outputGradient x.1 x.2.1 x.2.2) := by
    have hz₁ : (z₁.nextInverseHessian, z₁.nextGradient) =
        (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2,
          DFP.SecondLeg.outputGradient x.1 x.2.1 x.2.2) := by
      have hHspec : z₁.inverseHessian = H₁ := by rfl
      have hgspec : z₁.gradient = g₁ := by rfl
      have hAspec : z₁.secantMatrix = (TwoPhaseControls.second x.1).matrix := by rfl
      have hτspec : z₁.tau = (TwoPhaseControls.second x.1).tau := by rfl
      have hgspec' : z₁.gradient = (1 : ℝ) • ![
          (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1,
          x.1 ^ 2 * (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2] := by
        simpa [g₁] using hgspec
      simpa using (DFP.SecondLeg.outputEqStep z₁ x.1 x.2.1 x.2.2 1
        hHspec hgspec' hAspec hτspec)
    have hrawz : rawStep H₁ g₁ (TwoPhaseControls.second x.1) =
        (z₁.nextInverseHessian, z₁.nextGradient) := by rfl
    rw [hraw₁, hrawg₁, hrawz, hz₁]
  have hframe₂ : OrientedEigenframe.frame
      (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 0 0)
      (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 0 1)
      (DFP.SecondLeg.outputMetric x.1 x.2.1 x.2.2 1 1)
      (WithLp.toLp 2 (DFP.SecondLeg.outputGradient x.1 x.2.1 x.2.2)) =
      DFP.SecondLeg.frame x.1 x.2.1 x.2.2 :=
    orientedSecondFrame_eq x hcoord2
  have hcan := hcan hx
  have hsqrt :
      ((x.1 * Real.sqrt
          (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1) ^ 2) =
        x.1 ^ 2 * (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1 := by
    have hs := Real.sq_sqrt (le_of_lt hR)
    calc
      (x.1 * Real.sqrt
          (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1) ^ 2 =
          x.1 ^ 2 * (Real.sqrt
            (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1) ^ 2 := by ring
      _ = _ := by rw [hs]
  unfold map
  dsimp
  have hsqne : x.1 ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [if_neg hsqne]
  rw [hfirstRaw, hframe₁]
  rw [hrawSecond, hframe₂]
  have hrec : DFP.SecondLeg.recovered x.1 x.2.1 x.2.2 =
      (x.1 ^ 2 * (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1,
        (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).2) := hcan
  change ((DFP.SecondLeg.recovered x.1 x.2.1 x.2.2).1,
      (DFP.SecondLeg.recovered x.1 x.2.1 x.2.2).2,
      (DFP.SecondLeg.eigenvalues x.1 x.2.1 x.2.2).2) = _
  change ((DFP.SecondLeg.recovered x.1 x.2.1 x.2.2).1,
      (DFP.SecondLeg.recovered x.1 x.2.1 x.2.2).2,
      (DFP.SecondLeg.eigenvalues x.1 x.2.1 x.2.2).2) =
    ((x.1 * Real.sqrt
        (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).1) ^ 2,
      (DFP.SecondLeg.canonicalFactors x.1 x.2.1 x.2.2).2,
      (DFP.SecondLeg.spectralFactors x.1 x.2.1 x.2.2).2)
  rw [hrec, hsqrt]
  have hhigh := congrArg Prod.snd hspectrum
  rw [hhigh]

/-- At a nonzero signed scale `ε` with `|ε| < 1 / 4` and positive `p` and `h`,
the complete mixed observables at radius `ε ^ 2` equal the fixed-scale observables
when both low frame coordinates, the first-leg spectral factors, and its low
gradient factor are positive and its frame diagonalizes the metric and factors
the gradient. -/
private lemma observableMap_fixedScale_of_localData
    (ε p h : ℝ) (hε : ε ≠ 0) (hsmall : |ε| < (1 / 4 : ℝ))
    (hp : 0 < p) (hh : 0 < h)
    (hcoord1 : 0 < (DFP.FirstLeg.coordinates ε p h).1)
    (hcoord2 : 0 < (DFP.SecondLeg.coordinates ε p h).1)
    (hL : 0 < (DFP.FirstLeg.spectralFactors ε p h).1)
    (hH : 0 < (DFP.FirstLeg.spectralFactors ε p h).2)
    (hQ : 0 < (DFP.FirstLeg.gradientFactors ε p h).1)
    (hdiag1 : (DFP.FirstLeg.frame ε p h).transpose *
        DFP.FirstLeg.outputMetric ε p h * DFP.FirstLeg.frame ε p h =
      Matrix.diagonal ![ε ^ 4 * (DFP.FirstLeg.spectralFactors ε p h).1,
        (DFP.FirstLeg.spectralFactors ε p h).2])
    (hgrad1 : ∀ G : ℝ,
      (DFP.FirstLeg.frame ε p h).transpose *ᵥ
          (G • DFP.FirstLeg.outputGradient ε p h) =
        G • ![(DFP.FirstLeg.gradientFactors ε p h).1,
          ε ^ 2 * (DFP.FirstLeg.gradientFactors ε p h).2]) :
    observableMap ε (ε ^ 2, p, h) = DFP.TwoLeg.observableMap (ε, p, h) := by
  have hε4 : 0 < ε ^ 4 := by
    rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
    exact pow_pos (sq_pos_of_ne_zero hε) 2
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![h * p * ε ^ 4, h]
  let g₀ : Fin 2 → ℝ := ![(1 : ℝ), p * ε ^ 2]
  have hH₀ : H₀.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · dsimp [H₀]
      exact mul_pos (mul_pos hh hp) hε4
    · dsimp [H₀]
      exact hh
  have hA₀ : (TwoPhaseControls.first ε).matrix.PosDef :=
    firstControl_pos ε hsmall
  have hτ₀ : 0 < (TwoPhaseControls.first ε).tau := by
    rw [← TwoPhaseControls.phase_zero]
    exact TwoPhaseControls.tau_pos ε 0
  have hg₀ : g₀ ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun q : Fin 2 → ℝ ↦ q 0) hz
    change (1 : ℝ) = 0 at hz0
    norm_num at hz0
  let z₀ := DFP.AbstractSecantStep.ofMatrices H₀ g₀
    (TwoPhaseControls.first ε).matrix (TwoPhaseControls.first ε).tau
    hH₀ hA₀ hτ₀ hg₀
  have hrawz₀ : rawObservableStep H₀ g₀ (TwoPhaseControls.first ε) =
      (z₀.nextInverseHessian, z₀.nextGradient, z₀.displacement) := by
    rfl
  have hout₀ : (z₀.nextInverseHessian, z₀.nextGradient) =
      (DFP.FirstLeg.outputMetric ε p h, DFP.FirstLeg.outputGradient ε p h) := by
    have hHspec : z₀.inverseHessian = Matrix.diagonal ![h * p * ε ^ 4, h] := by
      rfl
    have hgspec : z₀.gradient = (1 : ℝ) • ![(1 : ℝ), p * ε ^ 2] := by
      dsimp [z₀, DFP.AbstractSecantStep.ofMatrices, g₀]
      simp
    have hAspec : z₀.secantMatrix = (TwoPhaseControls.first ε).matrix := by
      rfl
    have hτspec : z₀.tau = (TwoPhaseControls.first ε).tau := by
      rfl
    simpa using DFP.FirstLeg.outputEqStep z₀ ε p h 1
      hHspec hgspec hAspec hτspec
  have hmetric₀ : z₀.nextInverseHessian = DFP.FirstLeg.outputMetric ε p h :=
    congrArg Prod.fst hout₀
  have hgradient₀ : z₀.nextGradient = DFP.FirstLeg.outputGradient ε p h :=
    congrArg Prod.snd hout₀
  have hstep₀ : rawObservableStep H₀ g₀ (TwoPhaseControls.first ε) =
      (DFP.FirstLeg.outputMetric ε p h,
        DFP.FirstLeg.outputGradient ε p h, z₀.displacement) := by
    rw [hrawz₀, hmetric₀, hgradient₀]
  have hframe₁ := orientedFirstFrame_eq (ε, p, h) hcoord1
  have hgrad₁ : (DFP.FirstLeg.frame ε p h).transpose *ᵥ
      DFP.FirstLeg.outputGradient ε p h =
      ![(DFP.FirstLeg.gradientFactors ε p h).1,
        ε ^ 2 * (DFP.FirstLeg.gradientFactors ε p h).2] := by
    simpa using hgrad1 1
  let H₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal
    ![ε ^ 4 * (DFP.FirstLeg.spectralFactors ε p h).1,
      (DFP.FirstLeg.spectralFactors ε p h).2]
  let g₁ : Fin 2 → ℝ := ![(DFP.FirstLeg.gradientFactors ε p h).1,
    ε ^ 2 * (DFP.FirstLeg.gradientFactors ε p h).2]
  have hH₁ : H₁.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · dsimp [H₁]
      exact mul_pos hε4 hL
    · dsimp [H₁]
      exact hH
  have hA₁ : (TwoPhaseControls.second ε).matrix.PosDef :=
    secondControl_pos ε hsmall
  have hτ₁ : 0 < (TwoPhaseControls.second ε).tau := by
    rw [← TwoPhaseControls.phase_one]
    exact TwoPhaseControls.tau_pos ε 1
  have hg₁ : g₁ ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun q : Fin 2 → ℝ ↦ q 0) hz
    exact (ne_of_gt hQ) (by simpa [g₁] using hz0)
  let z₁ := DFP.AbstractSecantStep.ofMatrices H₁ g₁
    (TwoPhaseControls.second ε).matrix (TwoPhaseControls.second ε).tau
    hH₁ hA₁ hτ₁ hg₁
  have hrawz₁ : rawObservableStep H₁ g₁ (TwoPhaseControls.second ε) =
      (z₁.nextInverseHessian, z₁.nextGradient, z₁.displacement) := by
    rfl
  have hout₁ : (z₁.nextInverseHessian, z₁.nextGradient) =
      (DFP.SecondLeg.outputMetric ε p h, DFP.SecondLeg.outputGradient ε p h) := by
    have hHspec : z₁.inverseHessian = Matrix.diagonal
        ![ε ^ 4 * (DFP.FirstLeg.spectralFactors ε p h).1,
          (DFP.FirstLeg.spectralFactors ε p h).2] := by
      rfl
    have hgspec : z₁.gradient = (1 : ℝ) • ![
        (DFP.FirstLeg.gradientFactors ε p h).1,
        ε ^ 2 * (DFP.FirstLeg.gradientFactors ε p h).2] := by
      dsimp [z₁, DFP.AbstractSecantStep.ofMatrices, g₁]
      simp
    have hAspec : z₁.secantMatrix = (TwoPhaseControls.second ε).matrix := by
      rfl
    have hτspec : z₁.tau = (TwoPhaseControls.second ε).tau := by
      rfl
    simpa using DFP.SecondLeg.outputEqStep z₁ ε p h 1
      hHspec hgspec hAspec hτspec
  have hmetric₁ : z₁.nextInverseHessian = DFP.SecondLeg.outputMetric ε p h :=
    congrArg Prod.fst hout₁
  have hgradient₁ : z₁.nextGradient = DFP.SecondLeg.outputGradient ε p h :=
    congrArg Prod.snd hout₁
  have hstep₁ : rawObservableStep H₁ g₁ (TwoPhaseControls.second ε) =
      (DFP.SecondLeg.outputMetric ε p h,
        DFP.SecondLeg.outputGradient ε p h, z₁.displacement) := by
    rw [hrawz₁, hmetric₁, hgradient₁]
  have hframe₂ := orientedSecondFrame_eq (ε, p, h) hcoord2
  have hpow : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  unfold observableMap
  dsimp only
  rw [hpow, hstep₀, hframe₁, hdiag1, hgrad₁, hstep₁, hframe₂]
  unfold DFP.TwoLeg.observableMap
  rfl

/-- Away from zero signed scale and near the canonical base state, specializing
the independent radius to the squared scale recovers the fixed-scale complete
observable evaluator. -/
theorem observableMap_fixedScale :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      x.1 ≠ 0 →
        observableMap x.1 (x.1 ^ 2, x.2.1, x.2.2) = DFP.TwoLeg.observableMap x := by
  have hsmall : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), |x.1| < (1 / 4 : ℝ) := by
    have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ ↦ |x.1|) (0, 2, 1) :=
      continuousAt_fst.abs
    have hbase : (fun x : ℝ × ℝ × ℝ ↦ |x.1|) (0, 2, 1) < 1 / 4 := by
      norm_num
    exact hc.eventually (Iio_mem_nhds hbase)
  have hp : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), 0 < x.2.1 := by
    have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (0, 2, 1) :=
      continuousAt_fst.comp continuousAt_snd
    have hbase : (0 : ℝ) < 2 := by
      norm_num
    exact hc.eventually (Ioi_mem_nhds hbase)
  have hh : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ), 0 < x.2.2 := by
    have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (0, 2, 1) :=
      continuousAt_snd.comp continuousAt_snd
    have hbase : (0 : ℝ) < 1 := by
      norm_num
    exact hc.eventually (Ioi_mem_nhds hbase)
  have hfirstcoord := DFP.FirstLeg.frameOriented
  have hsecondcoord := DFP.SecondLeg.frameOriented
  have hfac := DFP.FirstLeg.factorsAnalytic.continuousAt
  have hspectral := continuousAt_fst.comp hfac
  have hgradient := continuousAt_fst.comp (continuousAt_snd.comp hfac)
  have hL : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      0 < (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1 := by
    have hc : ContinuousAt
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) :=
      (continuousAt_fst.comp hspectral)
    have hbase : (DFP.FirstLeg.spectralFactors 0 2 1).1 = 2 := by
      simpa only [DFP.FirstLeg.factors] using
        congrArg (fun y ↦ y.1.1) DFP.FirstLeg.factorsBase
    apply hc.eventually
    have hbasePos : 0 < (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) := by
      change 0 < (DFP.FirstLeg.spectralFactors 0 2 1).1
      rw [hbase]
      norm_num
    exact Ioi_mem_nhds hbasePos
  have hH : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      0 < (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2 := by
    have hc : ContinuousAt
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2) (0, 2, 1) :=
      (continuousAt_snd.comp hspectral)
    have hbase : (DFP.FirstLeg.spectralFactors 0 2 1).2 = 1 := by
      simpa only [DFP.FirstLeg.factors] using
        congrArg (fun y ↦ y.1.2) DFP.FirstLeg.factorsBase
    apply hc.eventually
    have hbasePos : 0 < (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2) (0, 2, 1) := by
      change 0 < (DFP.FirstLeg.spectralFactors 0 2 1).2
      rw [hbase]
      norm_num
    exact Ioi_mem_nhds hbasePos
  have hQ : ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      0 < (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1 := by
    have hc : ContinuousAt
        (fun x : ℝ × ℝ × ℝ ↦
          (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) :=
      (continuousAt_fst.comp hgradient)
    have hbase : (DFP.FirstLeg.gradientFactors 0 2 1).1 = 1 := by
      simpa only [DFP.FirstLeg.factors] using
        congrArg (fun y ↦ y.2.1.1) DFP.FirstLeg.factorsBase
    apply hc.eventually
    have hbasePos : 0 < (fun x : ℝ × ℝ × ℝ ↦
        (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1) (0, 2, 1) := by
      change 0 < (DFP.FirstLeg.gradientFactors 0 2 1).1
      rw [hbase]
      norm_num
    exact Ioi_mem_nhds hbasePos
  filter_upwards [hsmall, hp, hh, hfirstcoord, hsecondcoord, hL, hH, hQ,
    DFP.FirstLeg.frameDiagonalization, DFP.FirstLeg.gradientFactorization]
    with x hsmall hp hh hcoord1 hcoord2 hL hH hQ hdiag1 hgrad1
  intro hε
  exact observableMap_fixedScale_of_localData x.1 x.2.1 x.2.2 hε hsmall hp hh
    hcoord1 hcoord2 hL hH hQ hdiag1 hgrad1

end DFP.TwoLeg.Mixed
