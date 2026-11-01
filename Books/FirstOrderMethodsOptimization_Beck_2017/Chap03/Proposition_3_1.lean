module

public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Proposition 3.1: membership in the norm subdifferential at the origin is exactly
the pointwise support inequality `g y ≤ ‖y‖`. -/
#check (_root_.mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm :
  ∀ {g : StrongDual ℝ E},
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ∀ y : E, g y ≤ ‖y‖)

/- Helper for Proposition 3.1: a subgradient of the norm at the origin satisfies the standard
pointwise dual estimate `|g y| ≤ ‖y‖`. -/
#check (_root_.abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero :
  ∀ {g : StrongDual ℝ E},
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) → ∀ y : E, |g y| ≤ ‖y‖)

/- Helper for Proposition 3.1: every dual vector with `‖g‖ ≤ 1` is a subgradient of the norm at
the origin. -/
#check (_root_.mem_strongDualSubdifferential_norm_zero_of_norm_le_one :
  ∀ {g : StrongDual ℝ E},
    ‖g‖ ≤ 1 → g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)))

/- Proposition 3.1: the subdifferential of the norm at the origin is the closed unit ball of the
dual norm on `E*`. -/
#check (_root_.strongDualSubdifferential_norm_zero_eq_closedBall :
  ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) = closedBall (0 : StrongDual ℝ E) 1)

/- Membership in the norm subdifferential at the origin is equivalent to the dual norm bound
`‖g‖ ≤ 1`. -/
#check (_root_.mem_strongDualSubdifferential_norm_zero_iff :
  ∀ {g : StrongDual ℝ E},
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ‖g‖ ≤ 1)

end
