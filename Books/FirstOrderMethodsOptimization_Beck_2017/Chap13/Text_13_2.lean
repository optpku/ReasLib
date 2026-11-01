import ReasLib.Optimization.Algorithms.ConditionalGradient.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_4

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Textbook notation for the generalized conditional-gradient norm `S(x)` with ambient smooth term
`f` and nonsmooth term `g`. -/
notation "S[" f ", " g "](" x ")" => generalized_conditional_gradient_norm f g x

/- Text 13.2: the generalized conditional-gradient gap objective. -/
#check (generalized_conditional_gradient_gap_objective :
  (E → ℝ) → (E → EReal) → E → E → EReal)

/- Text 13.2: evaluating the gap objective gives
`⟪∇ f(x), x - p⟫ + g(x) - g(p)`. -/
#check (generalized_conditional_gradient_gap_objective_apply :
  ∀ (f : E → ℝ) (g : E → EReal) (x p : E),
    generalized_conditional_gradient_gap_objective f g x p =
      ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p)

/- Text 13.2: the generalized conditional-gradient norm. -/
#check (generalized_conditional_gradient_norm :
  (E → ℝ) → (E → EReal) → E → EReal)

/- Text 13.2: the generalized conditional-gradient norm is the supremum of the gap range. -/
#check (generalized_conditional_gradient_norm_eq_sSup_gap_objective :
  ∀ (f : E → ℝ) (g : E → EReal) (x : E),
    S[f, g](x) = sSup (Set.range (generalized_conditional_gradient_gap_objective f g x)))

/- Text 13.2: the generalized conditional-gradient quantity is the supremum of
`⟪∇ f(x), x - p⟫ + g(x) - g(p)` over all search points. -/
#check (generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub :
  ∀ (f : E → ℝ) (g : E → EReal) (x : E),
    S[f, g](x) =
      sSup (Set.range (fun p ↦ ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p)))

variable {f : E → ℝ} {g : E → EReal} {x y z : E}

/- Text 13.2: decreasing the linearized subproblem value increases the gap value. -/
#check (EReal.sub_le_sub le_rfl :
  generalized_conditional_gradient_subproblem f g x z ≤
      generalized_conditional_gradient_subproblem f g x y →
    generalized_conditional_gradient_gap_objective f g x y ≤
      generalized_conditional_gradient_gap_objective f g x z)

/- Text 13.2: any subproblem minimizer realizes the greatest gap value. -/
#check (generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin :
  ∀ {f : E → ℝ} {g : E → EReal} {x p : E},
    p ∈ generalized_conditional_gradient_argmin f g x →
      IsGreatest (Set.range (generalized_conditional_gradient_gap_objective f g x))
        (generalized_conditional_gradient_gap_objective f g x p))

/- Text 13.2: any subproblem minimizer attains the generalized conditional-gradient norm. -/
#check (generalized_conditional_gradient_norm_eq_of_mem_argmin :
  ∀ {f : E → ℝ} {g : E → EReal} {x p : E},
    p ∈ generalized_conditional_gradient_argmin f g x →
      S[f, g](x) = generalized_conditional_gradient_gap_objective f g x p)

end
