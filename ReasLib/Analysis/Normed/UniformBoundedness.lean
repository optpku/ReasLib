module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

public section

universe u v w

namespace ContinuousLinearMap

/-- The uniform boundedness principle for continuous real-linear maps: a pointwise bounded
family of maps from a real Banach space to a real normed space is uniformly bounded in
operator norm. -/
theorem uniformBoundedness_real {ι : Type u} {𝓧 : Type v} {𝓨 : Type w}
    [NormedAddCommGroup 𝓧] [NormedSpace ℝ 𝓧] [CompleteSpace 𝓧]
    [NormedAddCommGroup 𝓨] [NormedSpace ℝ 𝓨] {T : ι → 𝓧 →L[ℝ] 𝓨}
    (hT : ∀ x : 𝓧, ∃ C : ℝ, ∀ i : ι, ‖T i x‖ ≤ C) :
    ∃ C : ℝ, ∀ i : ι, ‖T i‖ ≤ C := by
  exact _root_.banach_steinhaus hT

end ContinuousLinearMap
