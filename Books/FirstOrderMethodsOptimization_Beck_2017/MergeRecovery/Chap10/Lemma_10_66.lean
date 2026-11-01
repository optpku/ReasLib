import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_5
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_62
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_11
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_14
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_65
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_66
import Mathlib
import ReasLib.MergeRecovery.PrivateAccess

local notation "Λ[" a "]" => primalCounterparts a

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped DualNorm

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- The exact line search stepsizes along the non-Euclidean descent ray
`α ↦ x - α ‖f'(x)‖_* xDagger`. -/
namespace uses_non_euclidean_exact_line_search_stepsize_rule

/- Bridge/view layer: the exact-line-search owner canonically supplies the exact-line-search
branch of `uses_non_euclidean_gradient_stepsize_rule` with sufficient-decrease coefficient
`1 / (2 L_f)`. -/
end uses_non_euclidean_exact_line_search_stepsize_rule

/- Helper for Lemma 10.66: any trial curvature above the non-Euclidean smoothness threshold
`L_f / (2 * (1 - γ))` satisfies the B4 acceptance test. -/
section SufficientDecreaseRule

variable {f : E → ℝ} {Lf : NNReal}
variable (hf : is_l_smooth_on f Set.univ Lf)
variable {x : ℕ → E} {L : ℕ → PosReal} {xDagger : ℕ → E}
variable (hstep :
  ∀ k : ℕ,
    x (k + 1) =
      x k -
        (‖fderiv ℝ f (x k)‖_* / (L k : ℝ)) • xDagger k)
variable (hDagger :
  ∀ k : ℕ,
    xDagger k ∈ Λ[fderiv ℝ f (x k)])

private abbrev source0_backtracking_B4_sufficient_decrease_coeff
    (Lf : NNReal) (s : PosReal)
    (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor) : ℝ :=
  (γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ))))

-- Proof sketch: rewrite `L k` as the constant parameter `barL`, apply Lemma 10.65 at the current
-- iterate with the chosen counterpart `xDagger k`, and then unfold the constant-case coefficient.
/- Lemma 10.66 (1), constant-stepsize branch: if every `L_k = barL` for some
`barL ∈ (L_f / 2, ∞)`, then each non-Euclidean gradient step satisfies the sufficient-decrease
estimate with coefficient `((barL : ℝ) - L_f / 2) / barL^2`. -/
end SufficientDecreaseRule

end
