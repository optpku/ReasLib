import Mathlib.Analysis.Calculus.Gradient.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Optimization.Algorithms.MirrorDescent.MirrorDescent

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 9.6: mirror_c_problem_functional. -/
#check (_root_.mirror_c_problem_functional :
    ∀ (ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ),
    StrongDual ℝ E)

/- Definition 9.6: mirror_c_problem_functional_apply. -/
#check (_root_.mirror_c_problem_functional_apply :
    ∀ (ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ),
    mirror_c_problem_functional ω xk s t x =
      t * s x - fderiv ℝ (fun y ↦ (ω y).toReal) xk x)

/- Definition 9.6: mirror_c_update_objective. -/
#check (_root_.mirror_c_update_objective :
    ∀ (g ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ),
    E → EReal)

/- Definition 9.6: mirror_c_update_objective_apply. -/
#check (_root_.mirror_c_update_objective_apply :
    ∀ (g ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ),
    mirror_c_update_objective g ω xk s t x =
      (((mirror_c_problem_functional ω xk s t x : ℝ) : EReal) +
        (t : EReal) * g x) +
        ω x)

/- Definition 9.6: is_mirror_c_trajectory. -/
#check (_root_.is_mirror_c_trajectory :
    ∀ (f g ω : E → EReal) (x : ℕ → E) (s : ℕ → StrongDual ℝ E) (t : ℕ → ℝ),
    Prop)

/- Definition 9.6: is_mirror_c_trajectory_step. -/
#check (_root_.is_mirror_c_trajectory_step :
    ∀ {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ),
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      s k ∈ ∂ₛ f(x k) ∧
      0 < t k ∧
      IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)))

/- Definition 9.6: is_mirror_c_trajectory.mem_effective_domain. -/
#check (_root_.is_mirror_c_trajectory.mem_effective_domain :
    ∀ {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ),
    x k ∈ effective_domain g)

/- Definition 9.6: is_mirror_c_trajectory.mem_subdifferential_domain. -/
#check (_root_.is_mirror_c_trajectory.mem_subdifferential_domain :
    ∀ {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ),
    x k ∈ subdifferential_domain ω)

/- Definition 9.6: is_mirror_c_trajectory.subgradient_mem. -/
#check (_root_.is_mirror_c_trajectory.subgradient_mem :
    ∀ {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ),
    s k ∈ ∂ₛ f(x k))

/- Definition 9.6: is_mirror_c_trajectory.stepsize_pos. -/
#check (_root_.is_mirror_c_trajectory.stepsize_pos :
    ∀ {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ),
    0 < t k)

/- Definition 9.6: is_mirror_c_trajectory.isMinOn. -/
#check (_root_.is_mirror_c_trajectory.isMinOn :
    ∀ {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ),
    IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)))

end
