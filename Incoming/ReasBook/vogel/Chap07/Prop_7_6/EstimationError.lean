/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.EstimationError
public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError
public import ReasLib.Analysis.InverseProblems.Nullspace
public import ReasLib.Analysis.InverseProblems.NoiseAmplification

/-!
# Estimation error in linear inverse problems

The estimation error subtracts the true input from the reconstruction of noisy data.
The expected squared error integrates its squared norm over the noise realizations.
The nullspace component projects the true input onto the kernel of the forward operator.
The noise-amplification trace is the trace of the reconstruction operator's adjoint
composed with the reconstruction operator on the finite-dimensional data space.
-/

universe u v w

section Error

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/- vogel | Chap07.Prop_7_6 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_6.EstimationError -/
#check (_root_.FilterRegularization.estimationError_def :
  ∀ (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (noise : F),
    _root_.FilterRegularization.estimationError R K fTrue noise = R (K fTrue + noise) - fTrue)

#check (_root_.FilterRegularization.estimationError :
  (R : F →L[ℝ] H) → (K : H →L[ℝ] F) → (fTrue : H) → (noise : F) → H)

end Error

section ExpectedError

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

#check (_root_.FilterRegularization.expectedSqEstimationError :
  (μ : MeasureTheory.Measure Ω) → (R : F →L[ℝ] H) → (K : H →L[ℝ] F) →
    (fTrue : H) → (η : Ω → F) → ℝ)

#check (_root_.FilterRegularization.expectedSqEstimationError_def :
  ∀ (μ : MeasureTheory.Measure Ω) (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (η : Ω → F),
    _root_.FilterRegularization.expectedSqEstimationError μ R K fTrue η =
      ∫ ω, ‖_root_.FilterRegularization.estimationError R K fTrue (η ω)‖ ^ 2 ∂μ)

end ExpectedError

section Nullspace

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

#check (_root_.FilterRegularization.nullspaceComponent :
  (K : H →L[ℝ] F) → (fTrue : H) → H)

#check (_root_.FilterRegularization.nullspaceComponent_eq_starProjection :
  ∀ (K : H →L[ℝ] F) (fTrue : H),
    _root_.FilterRegularization.nullspaceComponent K fTrue = K.ker.starProjection fTrue)

#check (_root_.FilterRegularization.nullspaceComponent_eq_sub_orthogonalProjection :
  ∀ (K : H →L[ℝ] F) (fTrue : H),
    _root_.FilterRegularization.nullspaceComponent K fTrue = fTrue - K.kerᗮ.starProjection fTrue)

end Nullspace

section Trace

variable {ι : Type u} [Fintype ι]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

#check (_root_.FilterRegularization.noiseAmplificationTrace :
  (R : EuclideanSpace ℝ ι →L[ℝ] H) → ℝ)

#check (_root_.FilterRegularization.noiseAmplificationTrace_eq_trace_adjoint_comp :
  ∀ (R : EuclideanSpace ℝ ι →L[ℝ] H),
    _root_.FilterRegularization.noiseAmplificationTrace R =
      LinearMap.trace ℝ (EuclideanSpace ℝ ι) ((R.adjoint.comp R).toLinearMap))

end Trace
