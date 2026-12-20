/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
public import ReasLib.Geometry.Euclidean.Plane.SignedAngle
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import all ReasLib.Optimization.DFP.AbstractSecantStep
import all ReasLib.Optimization.DFP.InverseUpdate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Raw amplitude and relative-frame observables

The raw two-step evaluator expresses the amplitude as the final gradient's low
coordinate in the second oriented eigenframe. The signed frame-angle increment
is the arctangent of the lower-left entry divided by the upper-left entry of
the product of the two oriented frames. These formulas agree with the amplitude
and frame-angle projections of the mixed observable map.

The step identities also relate the two raw evaluators' metric and gradient
projections and describe the base values at radius zero.
-/

public section

noncomputable section

open Filter
open scoped EuclideanSpace Matrix Topology

namespace DFP.TwoLeg.Mixed

/-- The metric and gradient projections of a physical raw step are the corresponding
    independent raw-step projections; only the third displacement component is extra. -/
lemma mixedRawObservableStep_pair_eq
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) :
    ((rawObservableStep H g control).1, (rawObservableStep H g control).2.1) =
      independentRawStep H g control := by
  -- Both evaluators use the same inverse-update and gradient formulas; the physical
  -- evaluator merely stores the additional displacement as a third component.
  apply Prod.ext
  · rfl
  · rfl

/-- The physical raw-step metric is the independent raw-step metric. -/
lemma mixedRawObservableStep_metric_eq
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) :
    (rawObservableStep H g control).1 =
      (independentRawStep H g control).1 := by
  -- Project the already established pair equality to its metric component.
  exact congrArg Prod.fst (mixedRawObservableStep_pair_eq H g control)

/-- The physical raw-step gradient is the independent raw-step gradient. -/
lemma mixedRawObservableStep_gradient_eq
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) :
    (rawObservableStep H g control).2.1 =
      (independentRawStep H g control).2 := by
  -- Project the pair equality to the updated gradient component.
  simpa only using congrArg Prod.snd (mixedRawObservableStep_pair_eq H g control)

/-- The independent raw evaluator's final low-gradient coordinate. -/
@[expose]
def mixedIndependentRawAmplitude (b r p h : ℝ) : ℝ :=
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h * p * r ^ 2, h]
  let g₀ : Fin 2 → ℝ := ![(1 : ℝ), p * r]
  let firstStep := independentRawStep H₀ g₀ (TwoPhaseControls.first b)
  let firstFrame := OrientedEigenframe.frame
    (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
    (WithLp.toLp 2 firstStep.2)
  let H₁ := firstFrame.transpose * firstStep.1 * firstFrame
  let g₁ := firstFrame.transpose *ᵥ firstStep.2
  let secondStep := independentRawStep H₁ g₁ (TwoPhaseControls.second b)
  let secondFrame := OrientedEigenframe.frame
    (secondStep.1 0 0) (secondStep.1 0 1) (secondStep.1 1 1)
    (WithLp.toLp 2 secondStep.2)
  (secondFrame.transpose *ᵥ secondStep.2) 0

/-- The independent raw evaluator's relative-frame signed coordinate. -/
@[expose]
def mixedIndependentRawFrameAngle (b r p h : ℝ) : ℝ :=
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h * p * r ^ 2, h]
  let g₀ : Fin 2 → ℝ := ![(1 : ℝ), p * r]
  let firstStep := independentRawStep H₀ g₀ (TwoPhaseControls.first b)
  let firstFrame := OrientedEigenframe.frame
    (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
    (WithLp.toLp 2 firstStep.2)
  let H₁ := firstFrame.transpose * firstStep.1 * firstFrame
  let g₁ := firstFrame.transpose *ᵥ firstStep.2
  let secondStep := independentRawStep H₁ g₁ (TwoPhaseControls.second b)
  let secondFrame := OrientedEigenframe.frame
    (secondStep.1 0 0) (secondStep.1 0 1) (secondStep.1 1 1)
    (WithLp.toLp 2 secondStep.2)
  EuclideanPlane.SignedAngle.coordinate (firstFrame * secondFrame)

/-- The physical amplitude equals the independent raw final low coordinate. -/
lemma mixedObservable_amplitude_eq_independentRaw
    (b r p h : ℝ) :
    (observableMap b (r, p, h)).amplitudeRatio =
      mixedIndependentRawAmplitude b r p h := by
  -- Rewrite each raw-step metric/gradient projection through the scalar bridge.
  unfold observableMap mixedIndependentRawAmplitude
  dsimp only
  simp_rw [mixedRawObservableStep_metric_eq, mixedRawObservableStep_gradient_eq]

/-- Along the canonical mixed input, the physical amplitude ratio equals the
independent raw evaluator's final low-gradient coordinate. -/
theorem amplitudeRatio_eq_raw_input
    (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    (observableMap θ.1 (input θ r)).amplitudeRatio =
      mixedIndependentRawAmplitude θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) := by
  simpa only [input] using
    mixedObservable_amplitude_eq_independentRaw θ.1 r
      (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)

/-- For each parameter in the set, if the independent raw amplitude agrees with
the normalized second-gradient low coordinate eventually near radius zero, then
the physical amplitude ratio agrees with that coordinate there. -/
theorem amplitudeRatio_eventuallyEq_secondGradientLow_of_raw
    {K : Set (ℝ × ℝ × ℝ)}
    (hraw : ∀ θ, θ ∈ K →
      (fun r ↦ mixedIndependentRawAmplitude θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) =ᶠ[𝓝 0]
        (fun r ↦ (independentRadiusSecondGradient (θ, r)).1)) :
    ∀ θ, θ ∈ K →
      (fun r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio) =ᶠ[𝓝 0]
        (fun r ↦ (independentRadiusSecondGradient (θ, r)).1) := by
  intro θ hθ
  have hpointwise : ∀ r : ℝ,
      (observableMap θ.1 (input θ r)).amplitudeRatio =
        mixedIndependentRawAmplitude θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) := by
    intro r
    exact amplitudeRatio_eq_raw_input θ r
  have hphysical :
      (fun r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio) =ᶠ[𝓝 0]
        (fun r ↦ mixedIndependentRawAmplitude θ.1 r
          (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) :=
    Filter.Eventually.of_forall hpointwise
  exact hphysical.trans (hraw θ hθ)

/-- If the independent raw amplitude agrees with the normalized second-gradient
low coordinate near each parameter and radius-zero pair, then the physical
amplitude ratio agrees with that coordinate on the same joint neighborhoods. -/
theorem amplitudeRatio_uncurry_eventuallyEq_secondGradientLow_of_raw
    {K : Set (ℝ × ℝ × ℝ)}
    (hraw : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ mixedIndependentRawAmplitude η.1 r
            (2 + η.2.1 * η.1 * r) (1 + η.2.2 * η.1 * r)) =ᶠ[𝓝 (θ, 0)]
        Function.uncurry
          (fun η r ↦ (independentRadiusSecondGradient (η, r)).1)) :
    ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
        Function.uncurry
          (fun η r ↦ (independentRadiusSecondGradient (η, r)).1) := by
  intro θ hθ
  have hpointwise : ∀ z : (ℝ × ℝ × ℝ) × ℝ,
      (observableMap z.1.1 (input z.1 z.2)).amplitudeRatio =
        mixedIndependentRawAmplitude z.1.1 z.2
          (2 + z.1.2.1 * z.1.1 * z.2) (1 + z.1.2.2 * z.1.1 * z.2) := by
    intro z
    exact amplitudeRatio_eq_raw_input z.1 z.2
  have hphysical :
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
        Function.uncurry
          (fun η r ↦ mixedIndependentRawAmplitude η.1 r
            (2 + η.2.1 * η.1 * r) (1 + η.2.2 * η.1 * r)) :=
    Filter.Eventually.of_forall hpointwise
  exact hphysical.trans (hraw θ hθ)

/-- The physical frame increment equals the independent raw relative-frame coordinate. -/
lemma mixedObservable_frameAngle_eq_independentRaw
    (b r p h : ℝ) :
    (observableMap b (r, p, h)).frameAngleIncrement =
      mixedIndependentRawFrameAngle b r p h := by
  -- The frame product depends only on the metric and gradient projections.
  unfold observableMap mixedIndependentRawFrameAngle
  dsimp only
  simp_rw [mixedRawObservableStep_metric_eq, mixedRawObservableStep_gradient_eq]

/-- The zero-radius independent raw step is stationary at the diagonal base. -/
lemma independentRawStep_zeroRadius_base (control : PlanarDFPControl) :
    independentRawStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control =
      (Matrix.diagonal ![(0 : ℝ), 1], ![(1 : ℝ), 0]) := by
  simpa [rawObservableStep_zeroRadius_base] using
    (mixedRawObservableStep_pair_eq
      (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control)
      |>.symm

/-- The zero-radius independent raw frame is the identity. -/
lemma independentRawStep_zeroRadius_frame (control : PlanarDFPControl) :
    OrientedEigenframe.frame
        ((independentRawStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).1 0 0)
        ((independentRawStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).1 0 1)
        ((independentRawStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).1 1 1)
        (WithLp.toLp 2
          (independentRawStep (Matrix.diagonal ![(0 : ℝ), 1]) ![(1 : ℝ), 0] control).2) = 1 := by
  rw [independentRawStep_zeroRadius_base]
  exact orientedEigenframe_zeroRadius_frame

/-- Conjugating the zero-radius step by the stationary first frame changes nothing. -/
lemma independentRawStep_zeroRadius_conjugated (control : PlanarDFPControl) :
    independentRawStep
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).transpose *
          Matrix.diagonal ![(0 : ℝ), 1] * 1)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).transpose *ᵥ ![(1 : ℝ), 0]) control =
      (Matrix.diagonal ![(0 : ℝ), 1], ![(1 : ℝ), 0]) := by
  simpa using independentRawStep_zeroRadius_base control

/-- An identity secant matrix makes the raw gradient change equal its displacement. -/
lemma rawObservableStep_gradientSub_eq_displacement_of_identity
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (τ : ℝ) :
    (rawObservableStep H g ⟨1, τ⟩).2.1 - g =
      (rawObservableStep H g ⟨1, τ⟩).2.2 := by
  unfold rawObservableStep
  dsimp
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The identity step exposes its updated gradient as input plus displacement. -/
lemma rawObservableStep_gradient_eq_add_displacement_of_identity
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) (τ : ℝ) :
    (rawObservableStep H g ⟨1, τ⟩).2.1 =
      g + (rawObservableStep H g ⟨1, τ⟩).2.2 := by
  have h := rawObservableStep_gradientSub_eq_displacement_of_identity H g τ
  ext i
  have hi := congrArg (fun v : Fin 2 → ℝ ↦ v i) h
  simpa only [Pi.sub_apply, Pi.add_apply, add_comm] using (sub_eq_iff_eq_add.mp hi)

/-- Under the usual secant-step side conditions, the physical raw displacement is the
    displacement field of the canonical abstract secant step. -/
lemma mixedRawObservableStep_displacement_eq
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) (hH : H.PosDef)
    (hcontrol : control.matrix.PosDef) (htau : 0 < control.tau) (hg : g ≠ 0) :
    (rawObservableStep H g control).2.2 =
      (DFP.AbstractSecantStep.ofMatrices H g control.matrix control.tau
        hH hcontrol htau hg).displacement := by
  -- The displacement field is the shared scalar-step formula after packaging the
  -- metric, control, and nonzero-gradient certificates in `ofMatrices`.
  rfl

/-- Negating an incoming raw gradient preserves the metric update and negates both
    the updated gradient and the displacement. -/
lemma rawObservableStep_negate_gradient
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (control : PlanarDFPControl) :
    rawObservableStep H (-g) control =
      ((rawObservableStep H g control).1,
        -(rawObservableStep H g control).2.1,
        -(rawObservableStep H g control).2.2) := by
  -- The preconditioned gradient changes sign, so the scalar step length is
  -- unchanged while both vector-valued outputs change sign.
  let v : Fin 2 → ℝ := H *ᵥ g
  let α : ℝ := control.tau * (g ⬝ᵥ v) / (v ⬝ᵥ (control.matrix *ᵥ v))
  let s : Fin 2 → ℝ := -(α • v)
  let y : Fin 2 → ℝ := control.matrix *ᵥ s
  have hraw : rawObservableStep H g control =
      (Matrix.inverseDFPUpdate H s y, g + y, s) := by
    simp only [rawObservableStep, v, α, s, y]
  have hnegv : H *ᵥ (-g) = -v := by
    simp only [v, Matrix.mulVec_neg]
  have hdotg : (-g) ⬝ᵥ (-v) = g ⬝ᵥ v := by
    rw [neg_dotProduct, dotProduct_neg]
    ring
  have hdotv : (-v) ⬝ᵥ (control.matrix *ᵥ (-v)) =
      v ⬝ᵥ (control.matrix *ᵥ v) := by
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
    ring
  have halpha' : control.tau * ((-g) ⬝ᵥ (-v)) /
      ((-v) ⬝ᵥ (control.matrix *ᵥ (-v))) = α := by
    rw [hdotg, hdotv]
  have hs : -(α • (-v)) = -s := by
    simp [s]
  have hmulneg (w : Fin 2 → ℝ) : control.matrix *ᵥ (-w) =
      -(control.matrix *ᵥ w) := by
    exact Matrix.mulVec_neg w control.matrix
  have hy : control.matrix *ᵥ (-(α • (-v))) = -y := by
    rw [hs]
    simpa only [y] using hmulneg s
  have halpha'' : control.tau * ((-g) ⬝ᵥ (-v)) /
      ((-v) ⬝ᵥ (-(control.matrix *ᵥ v))) = α := by
    rw [← Matrix.mulVec_neg v control.matrix]
    exact halpha'
  have hy' : -(control.matrix *ᵥ (α • (-v))) = -y := by
    rw [← Matrix.mulVec_neg (α • (-v)) control.matrix]
    exact hy
  have hnegraw : rawObservableStep H (-g) control =
      (Matrix.inverseDFPUpdate H (-s) (-y), -g + (-y), -s) := by
    simp only [rawObservableStep, hnegv, Matrix.mulVec_neg]
    rw [halpha'', hs, hy']
  rw [hnegraw, hraw]
  have hupdate : Matrix.inverseDFPUpdate H (-s) (-y) =
      Matrix.inverseDFPUpdate H s y := by
    have hnegone : (-1 : ℝ) ≠ 0 := by norm_num
    have hscaled := Matrix.inverseDFPUpdate_smul_pair H s y
      (c := (-1 : ℝ)) hnegone
    have hsneg : (-1 : ℝ) • s = -s := by
      ext i
      simp
    have hyneg : (-1 : ℝ) • y = -y := by
      ext i
      simp
    rw [hsneg, hyneg] at hscaled
    exact hscaled
  rw [hupdate]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ext i
      simp [add_comm]
    · rfl

/-- The raw relative-frame matrix is the product of the two oriented frames used by
    the independent evaluator. -/
@[expose] def mixedRawFrameAngleMatrix (b r p h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![h * p * r ^ 2, h]
  let g₀ : Fin 2 → ℝ := ![(1 : ℝ), p * r]
  let firstStep := independentRawStep H₀ g₀ (TwoPhaseControls.first b)
  let firstFrame := OrientedEigenframe.frame
    (firstStep.1 0 0) (firstStep.1 0 1) (firstStep.1 1 1)
    (WithLp.toLp 2 firstStep.2)
  let H₁ := firstFrame.transpose * firstStep.1 * firstFrame
  let g₁ := firstFrame.transpose *ᵥ firstStep.2
  let secondStep := independentRawStep H₁ g₁ (TwoPhaseControls.second b)
  let secondFrame := OrientedEigenframe.frame
    (secondStep.1 0 0) (secondStep.1 0 1) (secondStep.1 1 1)
    (WithLp.toLp 2 secondStep.2)
  firstFrame * secondFrame

/-- The raw relative-frame slope is its lower-left entry divided by its upper-left
    entry. -/
@[expose] def mixedRawFrameAngleSlope (b r p h : ℝ) : ℝ :=
  let M := mixedRawFrameAngleMatrix b r p h
  M 1 0 / M 0 0

/-- The signed raw frame angle is the arctangent of the scalar relative-frame slope. -/
lemma mixedRawFrameAngle_eq_arctan_slope (b r p h : ℝ) :
    mixedIndependentRawFrameAngle b r p h =
      Real.arctan (mixedRawFrameAngleSlope b r p h) := by
  simp only [mixedIndependentRawFrameAngle, mixedRawFrameAngleSlope,
    mixedRawFrameAngleMatrix, EuclideanPlane.SignedAngle.coordinate]

/-- The raw relative-frame slope along the canonical mixed input path is the scalar
    chart used by the angle germ. -/
@[expose] def mixedIndependentRawFrameAngleSlopeAlongInput
    (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  mixedRawFrameAngleSlope θ.1 r
    (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)

/-- The canonical raw frame angle is the arctangent of the pathwise relative-frame
    slope. -/
lemma mixedIndependentRawFrameAngleAlongInput_eq_arctan_slope
    (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r) =
      Real.arctan (mixedIndependentRawFrameAngleSlopeAlongInput θ r) := by
  exact mixedRawFrameAngle_eq_arctan_slope θ.1 r
    (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)

/-- The raw relative-frame angle vanishes at the removable zero-radius base. -/
lemma mixedRawFrameAngle_zero (b : ℝ) :
    mixedIndependentRawFrameAngle b 0 2 1 = 0 := by
  unfold mixedIndependentRawFrameAngle
  dsimp only
  have hH :
      Matrix.diagonal ![(1 : ℝ) * 2 * (0 : ℝ) ^ 2, 1] =
        Matrix.diagonal ![(0 : ℝ), 1] := by
    simp
  have hg : (![1, (2 : ℝ) * 0] : Fin 2 → ℝ) = ![(1 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp
  rw [hH, hg, independentRawStep_zeroRadius_base]
  have hframe :
      OrientedEigenframe.frame
          ((Matrix.diagonal ![(0 : ℝ), 1]) 0 0)
          ((Matrix.diagonal ![(0 : ℝ), 1]) 0 1)
          ((Matrix.diagonal ![(0 : ℝ), 1]) 1 1)
          (WithLp.toLp 2 ![(1 : ℝ), 0]) = 1 := by
    simpa [Matrix.diagonal_apply, Fin.isValue] using orientedEigenframe_zeroRadius_frame
  rw [hframe, independentRawStep_zeroRadius_conjugated, hframe]
  simp [EuclideanPlane.SignedAngle.coordinate_one]

/-- The pathwise raw relative-frame slope vanishes at radius zero. -/
lemma mixedIndependentRawFrameAngleSlopeAlongInput_zero
    (θ : ℝ × ℝ × ℝ) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ 0 = 0 := by
  have hangle := mixedRawFrameAngle_zero θ.1
  have hangleSlope := mixedRawFrameAngle_eq_arctan_slope θ.1 0 2 1
  have hslope : mixedRawFrameAngleSlope θ.1 0 2 1 = 0 := by
    have harctan : Real.arctan (mixedRawFrameAngleSlope θ.1 0 2 1) = 0 := by
      rw [← hangleSlope]
      exact hangle
    exact Real.arctan_eq_zero_iff.mp harctan
  simpa [mixedIndependentRawFrameAngleSlopeAlongInput] using hslope

end DFP.TwoLeg.Mixed
