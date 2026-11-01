import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Optimization.Algorithms.ProximalGradient.Trajectory

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

#check (_root_.proximal_gradient_step :
  (f g : E → EReal) → (x : E) → (L : PosReal) → Set E)

/- Algorithm 10.1 specifies explicit iterates, positive curvature parameters, and the set-valued
proximal-gradient update for the scaled nonsmooth term. Membership in the step is exactly
membership in the proximal set at the forward gradient point. -/
#check (_root_.mem_proximal_gradient_step_iff :
  ∀ {f g : E → EReal} {x xNext : E} {L : PosReal},
    xNext ∈ proximal_gradient_step f g x L ↔
      xNext ∈ prox[((((1 / L : PosReal) : EReal) • g))]
        (x - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) x))

#check (_root_.is_proximal_gradient_trajectory :
  (f g : E → EReal) → (x : ℕ → E) → (L : ℕ → PosReal) → Prop)

#check (_root_.is_proximal_gradient_trajectory_step :
  ∀ {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal},
    is_proximal_gradient_trajectory f g x L → ∀ k : ℕ,
      x k ∈ interior (effective_domain f) ∧
        x (k + 1) ∈ proximal_gradient_step f g (x k) (L k))

#check (_root_.proximal_gradient_trajectory_mem_interior_effective_domain :
  ∀ {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal},
    is_proximal_gradient_trajectory f g x L → ∀ k : ℕ,
      x k ∈ interior (effective_domain f))

#check (_root_.proximal_gradient_trajectory_iterate :
  ∀ {f g : E → EReal} {x : ℕ → E} {L : ℕ → PosReal},
    is_proximal_gradient_trajectory f g x L → (k : ℕ) →
      interior (effective_domain f))

end
