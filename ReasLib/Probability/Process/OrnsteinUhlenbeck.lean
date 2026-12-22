/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathSpace
public import ReasLib.Probability.Process.PathwiseIto

/-!
# The scalar Ornstein–Uhlenbeck solution formula

For a continuous real driver, the stochastic convolution at time `t` is
the totalized dyadic pathwise Itô integral of the exponential kernel
`s ↦ exp (b * (t - s))` over `[0, t]`, scaled by the diffusion
coefficient. The variation-of-constants path adds this term to the
homogeneous evolution of the initial value.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 26.
-/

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
    σ * PathwiseIto.pathwiseItoIntegralAlong (ornsteinUhlenbeckKernel b t) w
      TimePartition.dyadicPartitionSequence t

/-- At time `t`, the Ornstein–Uhlenbeck convolution equals `σ` times the totalized dyadic
pathwise Itô integral of the kernel at horizon `t` against `w`. -/
theorem ornsteinUhlenbeckStochasticConvolution_apply
    (σ b : ℝ) (w : BrownianPathSpace) (t : NNReal) :
    ornsteinUhlenbeckStochasticConvolution σ b w t =
      σ * PathwiseIto.pathwiseItoIntegralAlong (ornsteinUhlenbeckKernel b t) w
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
        σ * PathwiseIto.pathwiseItoIntegralAlong (ornsteinUhlenbeckKernel b t) w
          TimePartition.dyadicPartitionSequence t := by
  rw [ornsteinUhlenbeckSolutionPath, ornsteinUhlenbeckStochasticConvolution_apply]

end ProbabilityTheory
