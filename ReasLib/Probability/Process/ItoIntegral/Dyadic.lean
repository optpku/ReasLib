module

public import ReasLib.Probability.Martingale.Local
public import ReasLib.Probability.Process.PathwiseIto

@[expose] public section

open MeasureTheory

universe u

namespace ProbabilityTheory.IsContinuousLocalMartingale

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} {ℱ : Filtration NNReal mΩ} {M : NNReal → Ω → ℝ}

/-- The dyadic pathwise realization of `∫ H dM` applies the totalized pathwise Itô integral
along the dyadic partitions to each continuous sample path of the local martingale `M`,
with integrand given by the corresponding sample path of `H`. -/
noncomputable def dyadicItoIntegralProcess (hM : IsContinuousLocalMartingale ℱ μ M)
    (H : NNReal → Ω → ℝ) : NNReal → Ω → ℝ :=
  fun T ω ↦
    _root_.pathwiseItoIntegralAlong
      (fun t : NNReal ↦ H t ω)
      (⟨fun t : NNReal ↦ M t ω, hM.continuous ω⟩ : ContinuousMap NNReal ℝ)
      TimePartition.dyadicPartitionSequence T

/-- At time `T` and sample `ω`, the dyadic integral process is the totalized pathwise Itô
integral of `H · ω` against the continuous path `M · ω` along the dyadic partitions up to `T`. -/
theorem dyadicItoIntegralProcess_apply (hM : IsContinuousLocalMartingale ℱ μ M)
    (H : NNReal → Ω → ℝ) (T : NNReal) (ω : Ω) :
    hM.dyadicItoIntegralProcess H T ω =
      _root_.pathwiseItoIntegralAlong
        (fun t : NNReal ↦ H t ω)
        (⟨fun t : NNReal ↦ M t ω, hM.continuous ω⟩ : ContinuousMap NNReal ℝ)
        TimePartition.dyadicPartitionSequence T := rfl

end ProbabilityTheory.IsContinuousLocalMartingale
