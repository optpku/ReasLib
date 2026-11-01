import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
import ReasLib.Optimization.Algorithms.ProximalGradient.Dual

-- Declarations for this item will be appended below by the statement pipeline.

universe u v

noncomputable section

open scoped Gradient

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

#check (_root_.dual_based_proximal_gradient_dual_lipschitz_constant :
  (A : E →L[ℝ] V) → (σ : PosReal) → ℝ)

#check (_root_.dual_based_proximal_gradient_dual_lipschitz_constant_eq :
  ∀ (A : E →L[ℝ] V) (σ : PosReal),
    dual_based_proximal_gradient_dual_lipschitz_constant A σ =
      ‖A‖ ^ (2 : ℕ) / (σ : ℝ))

#check (_root_.DualBasedProximalGradientDualStepsizeParameter :
  (A : E →L[ℝ] V) → (σ : PosReal) → Type)

#check (_root_.DualBasedProximalGradientDualStepsizeParameter.lower_bound :
  ∀ {A : E →L[ℝ] V} {σ : PosReal}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ),
    dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ))

#check (_root_.dual_based_proximal_gradient_dual_step :
  (G : V → EReal) → (gradF : V → V) → (L : PosReal) → (yk : V) → Set V)

#check (_root_.mem_dual_based_proximal_gradient_dual_step_iff :
  ∀ {G : V → EReal} {gradF : V → V} {L : PosReal} {yk yNext : V},
    yNext ∈ dual_based_proximal_gradient_dual_step G gradF L yk ↔
      yNext ∈ prox[((((1 / L : PosReal) : EReal) • G))]
        (yk - (1 / L : ℝ) • gradF yk))

/- Algorithm 12.1 specifies an initial point `y^0 = y0`, a constant positive parameter
`L ≥ ‖A‖² / σ`, and the proximal-gradient recursion for the dual objective `F + G`.
The trajectory starts at `y0`; at every index its current iterate lies in the interior of the
effective domain of `F` and its next iterate satisfies the constant-parameter proximal update. -/
#check (_root_.is_dual_based_proximal_gradient_dual_trajectory :
  ∀ (F G : V → EReal) [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal},
    (L : DualBasedProximalGradientDualStepsizeParameter A σ) →
    (y : ℕ → V) → (y0 : V) → Prop)

#check (_root_.is_dual_based_proximal_gradient_dual_trajectory_zero :
  ∀ {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ} {y : ℕ → V} {y0 : V},
    is_dual_based_proximal_gradient_dual_trajectory F G L y y0 → y 0 = y0)

#check (_root_.is_dual_based_proximal_gradient_dual_trajectory_step :
  ∀ {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ} {y : ℕ → V} {y0 : V},
    is_dual_based_proximal_gradient_dual_trajectory F G L y y0 → ∀ k : ℕ,
      y k ∈ interior (effective_domain F) ∧
        y (k + 1) ∈ proximal_gradient_step F G (y k) (L : PosReal))

end

section

variable {V : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

#check (_root_.dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step :
  ∀ (F G : V → EReal) (L : PosReal) (yk : V),
    dual_based_proximal_gradient_dual_step
      G (fun y : V ↦ ∇ (fun z : V ↦ (F z).toReal) y) L yk =
        proximal_gradient_step F G yk L)

#check (_root_.is_dual_based_proximal_gradient_dual_trajectory.toIsProximalGradientTrajectory :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : V → EReal} {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ} {y : ℕ → V} {y0 : V},
    is_dual_based_proximal_gradient_dual_trajectory F G L y y0 →
      is_proximal_gradient_trajectory F G y (fun _ ↦ (L : PosReal)))

end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

#check (_root_.dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound :
  ∀ (σ : PosReal),
    dual_based_proximal_gradient_dual_lipschitz_constant
      (ContinuousLinearMap.id ℝ E) σ ≤ ((σ⁻¹ : PosReal) : ℝ))

#check (_root_.dual_based_proximal_gradient_identity_stepsize_parameter :
  (σ : PosReal) → DualBasedProximalGradientDualStepsizeParameter
    (ContinuousLinearMap.id ℝ E) σ)

end
