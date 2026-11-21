module

public import ReasLib.Optimization.Algorithms.ConditionalGradient.Iteration
public import ReasLib.Optimization.Algorithms.ConditionalGradient.Subproblem
public import ReasLib.Analysis.Convex.ConstrainedFunction
public import ReasLib.Analysis.Convex.ExtendedIndicator

@[expose] public section
noncomputable section
universe u
open scoped Gradient
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point belongs to the generalized conditional-gradient argmin set with extended-indicator
regularizer exactly when it is feasible and minimizes the linearized inner-product objective. -/
theorem mem_generalized_conditional_gradient_argmin_extendedIndicator_iff
    {f : E → EReal} {C : Set E} (hC : C.Nonempty) {xk p : E} :
    p ∈ generalized_conditional_gradient_argmin
        (fun x ↦ (f x).toReal) (extendedIndicator C) xk ↔
      p ∈ C ∧ IsMinOn (fun q ↦ inner ℝ q (∇ (fun x ↦ (f x).toReal) xk)) C p := by
  rcases hC with ⟨z, hz⟩
  rw [generalized_conditional_gradient_argmin_def]
  change
    p ∈ unconstrained_problem_solutions
      ((fun q ↦ ((inner ℝ q (∇ (fun x ↦ (f x).toReal) xk) : ℝ) : EReal)) + extendedIndicator C) ↔
      p ∈ C ∧ IsMinOn (fun q ↦ inner ℝ q (∇ (fun x ↦ (f x).toReal) xk)) C p
  rw [unconstrained_problem_solutions_composite_indicator_eq
      (fun q ↦ ((inner ℝ q (∇ (fun x ↦ (f x).toReal) xk) : ℝ) : EReal))
      C
      ⟨z, hz, by simp [effective_domain]⟩
      (fun y hy ↦ by simp),
    mem_constrained_problem_solutions_iff]
  constructor
  · rintro ⟨hpC, hpmin⟩
    refine ⟨hpC, ?_⟩
    rw [isMinOn_iff] at hpmin ⊢
    simpa using hpmin
  · rintro ⟨hpC, hpmin⟩
    refine ⟨hpC, ?_⟩
    rw [isMinOn_iff] at hpmin ⊢
    simpa using hpmin

/-- A generalized conditional-gradient trajectory with extended-indicator regularizer starts from
a feasible point. -/
theorem is_conditional_gradient_trajectory_zero
    {f : E → EReal} {C : Set E} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory
      (fun y ↦ (f y).toReal) (extendedIndicator C) x p t) :
    x 0 ∈ C := by
  simpa [effective_domain_extendedIndicator] using h.zero_mem_effective_domain

/-- At each iteration, a generalized conditional-gradient trajectory with extended-indicator
regularizer chooses a feasible linearized minimizer and makes the prescribed affine update. -/
theorem is_conditional_gradient_trajectory_step
    {f : E → EReal} {C : Set E} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory
      (fun y ↦ (f y).toReal) (extendedIndicator C) x p t) (k : ℕ) :
    p k ∈ C ∧
      IsMinOn (fun q ↦ inner ℝ q (∇ (fun y ↦ (f y).toReal) (x k))) C (p k) ∧
      x (k + 1) = x k + (t k : ℝ) • (p k - x k) := by
  rcases is_generalized_conditional_gradient_trajectory_step h k with ⟨hp, hstep⟩
  rcases
      (mem_generalized_conditional_gradient_argmin_extendedIndicator_iff
        ⟨x 0, is_conditional_gradient_trajectory_zero h⟩).mp hp with
    ⟨hpC, hpmin⟩
  exact ⟨hpC, hpmin, hstep⟩

end
