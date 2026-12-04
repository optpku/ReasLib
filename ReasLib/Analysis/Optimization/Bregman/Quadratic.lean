module

public import ReasLib.Analysis.Optimization.Bregman
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Convex.StrongConvexity.Indicator
import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Bregman distance of the half-squared norm is half the squared distance
between the two points. -/
theorem bregmanDistance_halfSquaredNorm_eq_half_norm_sub_sq (x y : E) :
    bregmanDistance (Function.toEReal (fun z : E ↦ ‖z‖ ^ (2 : ℕ) / 2)) x y =
      ‖x - y‖ ^ (2 : ℕ) / 2 := by
  -- Expand the quadratic Bregman distance and use the squared-norm formula for the cross-term.
  rw [bregmanDistance_apply_real, gradient_half_squared_norm_div_two, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  nlinarith [norm_sub_sq_real x y]

/-- The extended-real lift of the half-squared norm has a subgradient at every point. -/
theorem mem_subdifferential_domain_halfSquaredNorm (z : E) :
    z ∈ subdifferential_domain (Function.toEReal (fun w : E ↦ ‖w‖ ^ (2 : ℕ) / 2)) := by
  let ω : E → ℝ := fun w ↦ ‖w‖ ^ (2 : ℕ) / 2
  have hconvex : ConvexOn ℝ Set.univ ω :=
    ((half_squared_norm_is_one_strongly_convex_on Set.univ convex_univ).strictConvexOn
      (by norm_num)).convexOn
  -- The Fréchet derivative of a convex differentiable function is a subgradient.
  have hsub : fderiv ℝ ω z ∈ subdifferentialAt ω z :=
    fderiv_mem_subdifferentialAt_of_convexOn_univ hconvex
      (hasGradientAt_half_squared_norm_div_two z).differentiableAt
  rw [mem_subdifferential_domain]
  exact ⟨fderiv ℝ ω z, by simpa [subdifferentialAt, Function.toEReal, ω] using! hsub⟩

/-- The extended-real lift of the half-squared norm is a Bregman potential of modulus
`1` on every convex subset of a complete real inner product space. -/
theorem halfSquaredNorm_isBregmanPotentialOn (C : Set E) (hC : Convex ℝ C) :
    IsBregmanPotentialOn (Function.toEReal (fun z : E ↦ ‖z‖ ^ (2 : ℕ) / 2)) C 1 := by
  let ω : E → ℝ := fun z ↦ ‖z‖ ^ (2 : ℕ) / 2
  refine
    { toIsProperExtendedRealFunction := Function.toEReal_isProper ω
      closed := ?_
      convex := ?_
      differentiableOn_subdifferential_domain := ?_
      subset_effective_domain := ?_
      sigma_pos := by norm_num
      strongConvexOn := ?_ }
  · -- Continuity of the real quadratic gives lower semicontinuity of its lift.
    exact Function.toEReal_lowerSemicontinuous_of_continuous (by continuity)
  · have hconvex : ConvexOn ℝ Set.univ ω :=
      ((half_squared_norm_is_one_strongly_convex_on Set.univ convex_univ).strictConvexOn
        (by norm_num)).convexOn
    exact Function.toEReal_isConvexFunction hconvex
  · -- The quadratic is differentiable everywhere, including on its subdifferential domain.
    intro x hx
    exact (hasGradientAt_half_squared_norm_div_two x).differentiableAt.differentiableWithinAt
  · -- The lifted quadratic is finite everywhere.
    intro x hx
    simp [effective_domain, Function.toEReal]
  · exact half_squared_norm_is_one_strongly_convex_on C hC
