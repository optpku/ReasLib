module

public import ReasLib.Analysis.Convex.ContDiff
public import ReasLib.Analysis.Convex.GradientMonotonicity

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : Set E} {f : E → ℝ}

/-- On a convex set `Q`, a real-valued function is `C¹` and convex if and only if it is
continuously differentiable on `Q` and its within-set gradient is monotone there. -/
theorem convexC1On_iff_gradientWithinMonotoneOn
    (hQ : Convex ℝ Q) :
    ConvexC1On Q f ↔
      ContDiffOn ℝ 1 f Q ∧ GradientWithinMonotoneOn Q f := by
  constructor
  · intro hf
    have hf_diff : DifferentiableOn ℝ f Q :=
      (convexC1On_contDiffOn hf).differentiableOn_one
    refine ⟨convexC1On_contDiffOn hf, ?_⟩
    exact
      (convexOn_iff_gradientWithinMonotoneOn hQ hf_diff).mp (convexC1On_convexOn hf)
  · rintro ⟨hf_contDiff, hmono⟩
    have hf_diff : DifferentiableOn ℝ f Q := hf_contDiff.differentiableOn_one
    refine ⟨hf_contDiff, ?_⟩
    exact (convexOn_iff_gradientWithinMonotoneOn hQ hf_diff).mpr hmono
