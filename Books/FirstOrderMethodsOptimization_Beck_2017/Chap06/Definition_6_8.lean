import Mathlib.Analysis.Normed.Group.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.SpecialFunctions.Huber

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

@[inherit_doc] notation "H[" μ "]" => huber_function μ

#check (huber_function : PosReal → E → ℝ)

/- Definition 6.8: evaluating the Huber function gives its defining piecewise radial formula. -/
#check (huber_function_apply : ∀ (μ : PosReal) (x : E),
    H[μ] x =
      if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2)

#check (huber_function_def : ∀ (μ : PosReal),
    (H[μ] : E → ℝ) =
      fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2)

#check (huber_function_of_norm_le : ∀ (μ : PosReal) {x : E},
    ‖x‖ ≤ μ → H[μ] x = (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ))

#check (huber_function_of_mu_lt_norm : ∀ (μ : PosReal) {x : E},
    μ < ‖x‖ → H[μ] x = ‖x‖ - μ / 2)

end
