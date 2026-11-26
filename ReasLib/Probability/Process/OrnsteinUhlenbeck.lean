module

public import ReasLib.Probability.Process.PathSpace
public import ReasLib.Probability.Process.PathwiseIto

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-- At horizon `t`, the scalar Ornstein–Uhlenbeck kernel is the exponential weight
`s ↦ exp (b (t - s))`, with subtraction in `ℝ`. -/
def ornsteinUhlenbeckKernel (b : ℝ) (t : NNReal) : NNReal → ℝ :=
  fun s ↦ Real.exp (b * ((t : ℝ) - (s : ℝ)))

/-- The Ornstein–Uhlenbeck kernel at horizon `t` evaluates at `s` to `exp (b (t - s))`. -/
theorem ornsteinUhlenbeckKernel_apply (b : ℝ) (t s : NNReal) :
    ornsteinUhlenbeckKernel b t s = Real.exp (b * ((t : ℝ) - (s : ℝ))) :=
  rfl

/-- The scalar Ornstein–Uhlenbeck stochastic convolution at `t` is the totalized dyadic
pathwise Itô integral of the exponential kernel against the continuous driver `w` on
`[0, t]`, scaled by the diffusion coefficient `σ`. -/
def ornsteinUhlenbeckStochasticConvolution (σ b : ℝ) (w : BrownianPathSpace) : NNReal → ℝ :=
  fun t ↦
    σ * pathwiseItoIntegralAlong (ornsteinUhlenbeckKernel b t) w
      TimePartition.dyadicPartitionSequence t

/-- At time `t`, the Ornstein–Uhlenbeck convolution equals `σ` times the totalized dyadic
pathwise Itô integral of the kernel at horizon `t` against `w`. -/
theorem ornsteinUhlenbeckStochasticConvolution_apply
    (σ b : ℝ) (w : BrownianPathSpace) (t : NNReal) :
    ornsteinUhlenbeckStochasticConvolution σ b w t =
      σ * pathwiseItoIntegralAlong (ornsteinUhlenbeckKernel b t) w
        TimePartition.dyadicPartitionSequence t :=
  rfl

/-- The scalar Ornstein–Uhlenbeck variation-of-constants path adds the stochastic
convolution driven by `w` to the homogeneous evolution `t ↦ exp (b t) * ξ`. -/
def ornsteinUhlenbeckSolutionPath (ξ σ b : ℝ) (w : BrownianPathSpace) : NNReal → ℝ :=
  fun t ↦ Real.exp (b * (t : ℝ)) * ξ + ornsteinUhlenbeckStochasticConvolution σ b w t

/-- At time `t`, the Ornstein–Uhlenbeck variation-of-constants path equals `exp (b t) * ξ`
plus `σ` times the totalized dyadic pathwise Itô integral of the kernel against `w`. -/
theorem ornsteinUhlenbeckSolutionPath_apply
    (ξ σ b : ℝ) (w : BrownianPathSpace) (t : NNReal) :
    ornsteinUhlenbeckSolutionPath ξ σ b w t =
      Real.exp (b * (t : ℝ)) * ξ +
        σ * pathwiseItoIntegralAlong (ornsteinUhlenbeckKernel b t) w
          TimePartition.dyadicPartitionSequence t := by
  rw [ornsteinUhlenbeckSolutionPath, ornsteinUhlenbeckStochasticConvolution_apply]

end ProbabilityTheory
