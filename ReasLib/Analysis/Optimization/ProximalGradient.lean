module

public import ReasLib.Analysis.Optimization.Proximal
public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The admissible next iterates of one proximal-gradient step from `x` with curvature parameter
`L` are the proximal points of `(1 / L) g` at the forward gradient point
`x - (1 / L) ∇ (f.toReal)(x)`. -/
def proximal_gradient_step (f g : E → EReal) (x : E) (L : Set.Ioi (0 : ℝ)) : Set E :=
  prox[((((1 / (L : ℝ) : ℝ) : EReal) • g))]
    (x - (1 / (L : ℝ) : ℝ) • ∇ (fun y ↦ (f y).toReal) x)

-- Proof sketch: unfold `proximal_gradient_step`; membership is by definition membership in the
-- corresponding proximal set of `(1 / L) g` at the forward gradient point.
/-- A point belongs to `proximal_gradient_step f g x L` exactly when it is a proximal point of the
scaled function `(1 / L) g` at `x - (1 / L) ∇ (f.toReal)(x)`. -/
@[simp] theorem mem_proximal_gradient_step_iff
    {f g : E → EReal} {x xNext : E} {L : Set.Ioi (0 : ℝ)} :
    xNext ∈ proximal_gradient_step f g x L ↔
      xNext ∈ prox[((((1 / (L : ℝ) : ℝ) : EReal) • g))]
        (x - (1 / (L : ℝ) : ℝ) • ∇ (fun y ↦ (f y).toReal) x) := Iff.rfl

/-- A sequence `x^k` follows the proximal gradient method for the composite
objective `f + g` with positive parameters `L_k` when, at every iteration `k`, the current
iterate lies in `int(dom(f))` and the next iterate satisfies
`x^(k+1) ∈ prox_{(1 / L_k) g}(x^k - (1 / L_k) ∇ f(x^k))`. -/
def is_proximal_gradient_trajectory
    (f g : E → EReal) (x : ℕ → E) (L : ℕ → Set.Ioi (0 : ℝ)) : Prop :=
  ∀ k : ℕ,
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k)

-- Proof sketch: specialize the defining universal clause in
-- `is_proximal_gradient_trajectory f g x L` at the iteration index `k`.
/-- A proximal-gradient trajectory satisfies the interior-domain requirement and the proximal
update rule at each iteration `k`. -/
theorem is_proximal_gradient_trajectory_step
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → Set.Ioi (0 : ℝ)}
    (h : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k) :=
  h k

/-- The current iterate of a proximal-gradient trajectory lies in `interior (effective_domain f)`.
-/
theorem proximal_gradient_trajectory_mem_interior_effective_domain
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → Set.Ioi (0 : ℝ)}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) :=
  (is_proximal_gradient_trajectory_step htraj k).1

/-- The iterate `x^k` of a proximal-gradient trajectory, viewed as a point of
`interior (effective_domain f)`. -/
def proximal_gradient_trajectory_iterate
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → Set.Ioi (0 : ℝ)}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    interior (effective_domain f) :=
  ⟨x k, proximal_gradient_trajectory_mem_interior_effective_domain htraj k⟩

end
