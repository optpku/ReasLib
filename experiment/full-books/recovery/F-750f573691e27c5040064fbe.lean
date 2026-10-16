import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_750f573691e27c5040064fbe



-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

/-  The proximal objective at `x` is the function `u ↦ f u + (1 / 2) * ‖u - x‖^2`. -/

def recovered_0 (f : E → EReal) (x : E) : E → EReal :=
  fun u ↦ f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal)

-- Proof sketch: unfold `proximal_objective`; the displayed identity is exactly its defining
-- formula.
/-  Evaluating the proximal objective at `u` expands to `f u + (1 / 2) ‖u - x‖²`. -/

example : @recovered_0 = @_root_.proximal_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (f : E → EReal) (x u : E) :
    proximal_objective f x u = f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.proximal_objective_apply
  | solve | apply _root_.proximal_objective_apply <;> assumption

#print axioms recovered_1

def recovered_2 (f : E → EReal) (x : E) : Set E :=
  {u | IsMinOn (proximal_objective f x) Set.univ u}


-- Proof sketch: unfold `prox`; membership in the resulting set is by definition the
-- statement that the candidate point is a global minimizer of the proximal objective.
/-  A point `u` belongs to `prox[f] x` exactly when it globally minimizes the proximal objective at
`x`. -/
@[simp]

example : @recovered_2 = @_root_.prox := rfl
#print axioms recovered_2

theorem recovered_3 {f : E → EReal} {x u : E} :
    u ∈ prox[f] x ↔ IsMinOn (proximal_objective f x) Set.univ u := by
  first
  | exact _root_.mem_proximal_mapping_iff
  | solve | apply _root_.mem_proximal_mapping_iff <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f g : E → EReal} {x y : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ u : E,
      proximal_objective f x u =
        ((a : ℝ) : EReal) * proximal_objective g y u + (c : EReal)) :
    prox[f] x = prox[g] y := by
  first
  | exact _root_.prox_eq_of_proximal_objective_eq_pos_mul_add_const
  | solve | apply _root_.prox_eq_of_proximal_objective_eq_pos_mul_add_const <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 (f : E → EReal) (c : ℝ) :
    prox[fun y : E ↦ f y + (c : EReal)] = prox[f] := by
  first
  | exact _root_.prox_add_const
  | solve | apply _root_.prox_add_const <;> assumption

#print axioms recovered_5
end



end Recovery_F_750f573691e27c5040064fbe
