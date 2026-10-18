import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b850a3de27869711168b3d54




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 9.6 is `source-facing`: the textbook gives an iterative composite mirror-descent
procedure through explicit iterates, chosen positive stepsizes, chosen subgradients of `f`, and
the explicit unconstrained argmin update (9.32). The owner abstractions already present in the
project for these ingredients are `effective_domain`, `subdifferential_domain`, `∂ₛ f(x)`, the
continuous-dual derivative `fderiv ℝ (fun y ↦ (ω y).toReal) xk`,
and mathlib's minimizer predicate `IsMinOn`, so this item is best recorded as the explicit
one-step objective together with a trajectory predicate. The later equation-(9.33) Bregman rewrite
belongs in a separate `bridge/view` file and should reuse this equation-(9.32) owner rather than
duplicate it. -/

/-  The continuous linear functional `t s - ω'(xk)` appearing in the one-step Mirror-C problem. -/

def recovered_0
    (ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) : StrongDual ℝ E :=
  t • s - fderiv ℝ (fun y ↦ (ω y).toReal) xk

-- Proof sketch: unfold `mirror_c_problem_functional`; evaluation at `x` is exactly the displayed
-- linear functional `t s x - ω'(xk)(x)`.
/-  Evaluating the Mirror-C problem functional at `x` gives the scalar linear term
`t s(x) - ω'(xk)(x)`. -/

example : @recovered_0 = @_root_.mirror_c_problem_functional := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_problem_functional ω xk s t x =
      t * s x - fderiv ℝ (fun y ↦ (ω y).toReal) xk x := by
  first
  | exact _root_.mirror_c_problem_functional_apply
  | exact _root_.mirror_c_problem_functional_apply (ω := ω) (xk := xk) (x := x) (s := s) (t := t)
  | solve | apply _root_.mirror_c_problem_functional_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (g ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) : E → EReal :=
  fun x ↦
    (((mirror_c_problem_functional ω xk s t x : ℝ) : EReal) +
      (t : EReal) * g x) +
      ω x

-- Proof sketch: unfold `mirror_c_update_objective`; the displayed identity is exactly its
-- defining lambda expression.
/-  Evaluating the Mirror-C one-step objective at `x` gives the linear term
`(t s - ω'(xk))(x)` together with the composite penalty `t g(x) + ω(x)`. -/

example : @recovered_2 = @_root_.mirror_c_update_objective := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (g ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_update_objective g ω xk s t x =
      (((mirror_c_problem_functional ω xk s t x : ℝ) : EReal) +
        (t : EReal) * g x) +
        ω x := by
  first
  | exact _root_.mirror_c_update_objective_apply
  | exact _root_.mirror_c_update_objective_apply (g := g) (ω := ω) (xk := xk) (x := x) (s := s) (t := t)
  | solve | apply _root_.mirror_c_update_objective_apply <;> assumption

#print axioms recovered_3

def recovered_4
    (f g ω : E → EReal) (x : ℕ → E) (s : ℕ → StrongDual ℝ E) (t : ℕ → ℝ) : Prop :=
  ∀ k,
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      s k ∈ ∂ₛ f(x k) ∧
      0 < t k ∧
      IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1))

-- Proof sketch: specialize the defining universal clause in
-- `is_mirror_c_trajectory f g ω x s t` at the iteration index `k`.
/-  A Mirror-C trajectory satisfies the domain, chosen-subgradient, positive-stepsize, and one-step
minimization conditions at each iteration. -/

example : @recovered_4 = @_root_.is_mirror_c_trajectory := rfl
#print axioms recovered_4

theorem recovered_5
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      s k ∈ ∂ₛ f(x k) ∧
      0 < t k ∧
      IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)) := by
  first
  | exact _root_.is_mirror_c_trajectory_step
  | exact _root_.is_mirror_c_trajectory_step (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory_step <;> assumption

#print axioms recovered_5

theorem is_mirror_c_trajectory.recovered_6
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ effective_domain g := by
  first
  | exact _root_.is_mirror_c_trajectory.mem_effective_domain
  | exact _root_.is_mirror_c_trajectory.mem_effective_domain (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.mem_effective_domain <;> assumption

#print axioms is_mirror_c_trajectory.recovered_6

theorem is_mirror_c_trajectory.recovered_7
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ subdifferential_domain ω := by
  first
  | exact _root_.is_mirror_c_trajectory.mem_subdifferential_domain
  | exact _root_.is_mirror_c_trajectory.mem_subdifferential_domain (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.mem_subdifferential_domain <;> assumption

#print axioms is_mirror_c_trajectory.recovered_7

theorem is_mirror_c_trajectory.recovered_8
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    s k ∈ ∂ₛ f(x k) := by
  first
  | exact _root_.is_mirror_c_trajectory.subgradient_mem
  | exact _root_.is_mirror_c_trajectory.subgradient_mem (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.subgradient_mem <;> assumption

#print axioms is_mirror_c_trajectory.recovered_8

theorem is_mirror_c_trajectory.recovered_9
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    0 < t k := by
  first
  | exact _root_.is_mirror_c_trajectory.stepsize_pos
  | exact _root_.is_mirror_c_trajectory.stepsize_pos (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.stepsize_pos <;> assumption

#print axioms is_mirror_c_trajectory.recovered_9

theorem is_mirror_c_trajectory.recovered_10
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)) := by
  first
  | exact _root_.is_mirror_c_trajectory.isMinOn
  | exact _root_.is_mirror_c_trajectory.isMinOn (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.isMinOn <;> assumption

#print axioms is_mirror_c_trajectory.recovered_10
end


end


end Recovery_F_b850a3de27869711168b3d54
