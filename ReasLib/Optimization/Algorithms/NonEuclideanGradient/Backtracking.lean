module

public import ReasLib.Analysis.Normed.StrongDual
public import ReasLib.Optimization.Algorithms.ProximalGradient.Backtracking
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The B4 acceptance test accepts a trial curvature `L` at the current point `x` with chosen
primal counterpart `xDagger` exactly when the objective decrease produced by the trial point is at
least `(γ / L) ‖f'(x)‖_*²`. -/
def non_euclidean_gradient_backtracking_B4_accepts
    (f : E → ℝ) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (L : PosReal) (x xDagger : E) : Prop :=
  let xNext := x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger
  f x - f xNext ≥
    (γ : ℝ) / (L : ℝ) * ‖fderiv ℝ f x‖ ^ (2 : ℕ)

/-- The B4 acceptance predicate is exactly the displayed sufficient-decrease inequality for the
trial curvature `L`. -/
theorem non_euclidean_gradient_backtracking_B4_accepts_iff
    (f : E → ℝ) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (L : PosReal) (x xDagger : E) :
    non_euclidean_gradient_backtracking_B4_accepts f γ L x xDagger ↔
      let xNext := x - (‖fderiv ℝ f x‖ / (L : ℝ)) • xDagger
      f x - f xNext ≥
        (γ : ℝ) / (L : ℝ) * ‖fderiv ℝ f x‖ ^ (2 : ℕ) :=
  Iff.rfl

/-- An index is a valid accepted-and-minimal geometric backtracking index when `f` is
differentiable at `x`, the chosen direction `xDagger` belongs to the primal counterpart set of
the derivative at `x`, the trial curvature `s η^i` satisfies the B4 sufficient-decrease test, and
every earlier geometric trial fails that test. -/
class is_backtracking_procedure_B4_index
    (f : E → ℝ) (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (x xDagger : E) (i : ℕ) : Prop where
  differentiableAt : DifferentiableAt ℝ f x
  counterpart_mem : xDagger ∈ primalCounterparts (fderiv ℝ f x)
  accepts :
    non_euclidean_gradient_backtracking_B4_accepts f γ
      (proximal_gradient_backtracking_trial_stepsize s η i) x xDagger
  minimal (j : ℕ) (hj : j < i) :
    ¬ non_euclidean_gradient_backtracking_B4_accepts f γ
        (proximal_gradient_backtracking_trial_stepsize s η j) x xDagger

/-- An accepted B4 backtracking index yields the corresponding acceptance fact as a `Fact`
instance. -/
instance is_backtracking_procedure_B4_index_accepts_fact
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    [h : is_backtracking_procedure_B4_index f s γ η x xDagger i] :
    Fact
      (non_euclidean_gradient_backtracking_B4_accepts f γ
        (proximal_gradient_backtracking_trial_stepsize s η i) x xDagger) :=
  ⟨h.accepts⟩

/-- A valid B4 backtracking index records differentiability of `f` at the current iterate `x`. -/
theorem is_backtracking_procedure_B4_index_differentiableAt
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i) :
    DifferentiableAt ℝ f x :=
  hi.differentiableAt

/-- A valid B4 backtracking index records that the chosen direction belongs to
`Λ_{f'(x)}`. -/
theorem is_backtracking_procedure_B4_index_counterpart_mem
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i) :
    xDagger ∈ primalCounterparts (fderiv ℝ f x) :=
  hi.counterpart_mem

/-- A valid B4 backtracking index has an accepted trial curvature `s η^i`. -/
theorem is_backtracking_procedure_B4_index_accepts
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i) :
    non_euclidean_gradient_backtracking_B4_accepts
      f γ (proximal_gradient_backtracking_trial_stepsize s η i) x xDagger :=
  hi.accepts

/-- A valid B4 backtracking index is minimal among the accepted geometric trials based on `s`. -/
theorem is_backtracking_procedure_B4_index_minimal
    {f : E → ℝ} {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {x xDagger : E} {i j : ℕ}
    (hi : is_backtracking_procedure_B4_index f s γ η x xDagger i)
    (hj : j < i) :
    ¬ non_euclidean_gradient_backtracking_B4_accepts
        f γ (proximal_gradient_backtracking_trial_stepsize s η j) x xDagger :=
  hi.minimal j hj

/-- A trajectory uses backtracking procedure B4 when, at every iteration `k`, the accepted
curvature estimate `L_k` is the first accepted geometric trial `s η^{i_k}` at the current
iterate `x^k` and chosen primal counterpart `xDagger^k`. -/
def uses_non_euclidean_backtracking_B4_rule
    (f : E → ℝ) (x : ℕ → E) (L : ℕ → PosReal) (xDagger : ℕ → E)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor) : Prop :=
  ∀ k : ℕ, ∃ i : ℕ,
    is_backtracking_procedure_B4_index f s γ η (x k) (xDagger k) i ∧
      L k = proximal_gradient_backtracking_trial_stepsize s η i

-- Proof sketch: specialize `uses_non_euclidean_backtracking_B4_rule` at iteration `k`; the
-- chosen index carries the acceptance fact as its `accepts` field, and the defining equality
-- identifies the actual curvature estimate `L_k` with that accepted trial.
/-- Under backtracking procedure B4, the chosen curvature estimate `L_k` satisfies the B4
acceptance inequality at the iterate `x^k` with chosen primal counterpart `xDagger^k`. -/
theorem uses_non_euclidean_backtracking_B4_rule_accepts
    {f : E → ℝ} {x : ℕ → E} {L : ℕ → PosReal} {xDagger : ℕ → E}
    {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : uses_non_euclidean_backtracking_B4_rule f x L xDagger s γ η)
    (k : ℕ) :
    non_euclidean_gradient_backtracking_B4_accepts
      f γ (L k) (x k) (xDagger k) := by
  rcases hrule k with ⟨i, hi, hLk⟩
  simpa [hLk] using is_backtracking_procedure_B4_index_accepts hi

end
