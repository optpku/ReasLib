module

public import ReasLib.Analysis.Normed.StrongDual
public import ReasLib.Optimization.Algorithms.ProximalGradient.Backtracking
public import ReasLib.Optimization.Algorithms.NonEuclideanGradient.ProximalGradient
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

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The B5 acceptance test accepts a trial curvature `L` at the current iterate `xk` exactly when
there exists an admissible non-Euclidean proximal-gradient step at `(xk, L)` whose next
iterate satisfies the quadratic upper-model inequality for `f`. -/
def non_euclidean_proximal_gradient_backtracking_B5_accepts
    (f g ω : E → EReal) (L : PosReal) (xk : E) : Prop :=
  ∃ xNext : E,
    non_euclidean_proximal_gradient_step f g ω xk L xNext ∧
      f xNext ≤
        f xk +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
            ((L : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) : ℝ) : EReal)

/-- The B5 acceptance predicate is exactly the displayed inequality
for some admissible non-Euclidean proximal-gradient step at `(xk, L)`. -/
@[simp] theorem non_euclidean_proximal_gradient_backtracking_B5_accepts_iff
    (f g ω : E → EReal) (L : PosReal) (xk : E) :
    non_euclidean_proximal_gradient_backtracking_B5_accepts f g ω L xk ↔
      ∃ xNext : E,
        non_euclidean_proximal_gradient_step f g ω xk L xNext ∧
        f xNext ≤
          f xk +
            ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
              ((L : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) : ℝ) : EReal) :=
  Iff.rfl

/-- A trial index `i` is valid for B5 at `xk` when the geometric trial `LPrev η^i` is the first
trial curvature satisfying the B5 acceptance inequality. -/
class IsBacktrackingProcedureB5Index
    (f g ω : E → EReal) (LPrev : PosReal)
    (η : ProximalGradientBacktrackingGrowthFactor) (xk : E) (i : ℕ) : Prop where
  accepts :
    non_euclidean_proximal_gradient_backtracking_B5_accepts
      f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η i) xk
  minimal (j : ℕ) (hj : j < i) :
    ¬ non_euclidean_proximal_gradient_backtracking_B5_accepts
        f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η j) xk

namespace IsBacktrackingProcedureB5Index

/-- An accepted geometric trial and rejection of every strictly earlier trial certify that
the given index is the first accepted index at `xk`. -/
instance ofFacts
    (f g ω : E → EReal) (LPrev : PosReal)
    (η : ProximalGradientBacktrackingGrowthFactor) (xk : E) (i : ℕ)
    [haccept : Fact (non_euclidean_proximal_gradient_backtracking_B5_accepts
      f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η i) xk)]
    [hminimal : Fact (∀ j : ℕ, j < i →
      ¬ non_euclidean_proximal_gradient_backtracking_B5_accepts
        f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η j) xk)] :
    IsBacktrackingProcedureB5Index f g ω LPrev η xk i :=
  ⟨haccept.out, hminimal.out⟩

/-- A valid B5 backtracking index records that `f` is differentiable at the current iterate
`xk`. -/
theorem differentiableAt
    (f g ω : E → EReal) {LPrev : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    {xk : E} {i : ℕ} (hi : IsBacktrackingProcedureB5Index f g ω LPrev η xk i) :
    is_differentiable_at f xk := by
  rcases hi.accepts with ⟨xNext, hstep, _⟩
  exact hstep.differentiable_at

/-- A valid B5 backtracking index is minimal among the accepted geometric trials based on
`LPrev`. -/
theorem not_accepts_of_lt
    (f g ω : E → EReal)
    {LPrev : PosReal} {η : ProximalGradientBacktrackingGrowthFactor} {xk : E} {i j : ℕ}
    (hi : IsBacktrackingProcedureB5Index f g ω LPrev η xk i)
    (hj : j < i) :
    ¬ non_euclidean_proximal_gradient_backtracking_B5_accepts
        f g ω (proximal_gradient_backtracking_trial_stepsize LPrev η j) xk :=
  hi.minimal j hj

end IsBacktrackingProcedureB5Index

/-- A non-Euclidean proximal-gradient run uses backtracking procedure B5 with
parameters `(s, η)` when `L_{-1} = s` and, at every iteration `k`, the accepted curvature
estimate `L_k` is the first geometric trial `L_{k-1} η^{i_k}` for which some admissible
non-Euclidean proximal-gradient step `x⁺` from `x^k` satisfies the quadratic upper-model inequality
`f(x⁺) ≤ f(x^k) + ⟪∇ f(x^k), x⁺ - x^k⟫ + (L / 2) ‖x⁺ - x^k‖²`. -/
class UsesNonEuclideanProximalGradientBacktrackingB5Rule
    (f g ω : E → EReal) (x : ℕ → E) (L : ℕ → PosReal)
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor) : Prop where
  existsIndex (k : ℕ) :
    ∃ i : ℕ,
      IsBacktrackingProcedureB5Index
        f g ω (proximal_gradient_backtracking_B2_previous_stepsize s L k) η
        (x k) i ∧
      L k =
        proximal_gradient_backtracking_trial_stepsize
          (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i

/-- A trajectory satisfies B5 when, at every iteration, its curvature equals the geometric
trial at the first accepted index based on the previous curvature. -/
instance UsesNonEuclideanProximalGradientBacktrackingB5Rule.ofFacts
    (f g ω : E → EReal) (x : ℕ → E) (L : ℕ → PosReal)
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor)
    [hindex : Fact (∀ k : ℕ, ∃ i : ℕ,
      IsBacktrackingProcedureB5Index
        f g ω (proximal_gradient_backtracking_B2_previous_stepsize s L k) η
        (x k) i ∧
      L k = proximal_gradient_backtracking_trial_stepsize
        (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i)] :
    UsesNonEuclideanProximalGradientBacktrackingB5Rule f g ω x L s η :=
  ⟨hindex.out⟩

/-- Under B5, the current iterate `x^k` is a differentiability point of `f`. -/
theorem UsesNonEuclideanProximalGradientBacktrackingB5Rule.differentiableAt
    (f g ω : E → EReal) {x : ℕ → E} {L : ℕ → PosReal}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : UsesNonEuclideanProximalGradientBacktrackingB5Rule
      f g ω x L s η)
    (k : ℕ) :
    is_differentiable_at f (x k) := by
  rcases hrule.existsIndex k with ⟨i, hi, _⟩
  exact hi.differentiableAt f g ω

/-- Under B5, the chosen curvature estimate `L_k` satisfies the B5 acceptance inequality at
iteration `k`. -/
theorem UsesNonEuclideanProximalGradientBacktrackingB5Rule.accepts
    (f g ω : E → EReal) {x : ℕ → E} {L : ℕ → PosReal}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : UsesNonEuclideanProximalGradientBacktrackingB5Rule
      f g ω x L s η)
    (k : ℕ) :
    non_euclidean_proximal_gradient_backtracking_B5_accepts f g ω (L k) (x k) := by
  rcases hrule.existsIndex k with ⟨i, hi, hLk⟩
  simpa [hLk] using hi.accepts

end
