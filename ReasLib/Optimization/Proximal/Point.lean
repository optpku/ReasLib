/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Existence
public import ReasLib.Optimization.Proximal.Envelope
public import ReasLib.Analysis.Convex.FunctionScaling
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The proximal-point method

A proximal-point trajectory starts from a prescribed point and chooses each
successor from the scaled proximal set at the current iterate. For a proper
lower semicontinuous convex objective on a proper real inner-product space,
this set is a singleton. The module defines its point-valued operator,
identifies its output as the minimizer of the Moreau penalized objective,
and shows that iteration of the operator gives a proximal-point trajectory.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

namespace ProximalPoint

section
variable {E : Type u} [NormedAddCommGroup E]

/-- A sequence is a proximal-point trajectory when it starts at `x0` and each successor
belongs to the scaled proximal correspondence of `g`. -/
def isTrajectory (g : E → EReal) (x0 : E) (c : PosReal) (x : ℕ → E) : Prop :=
  x 0 = x0 ∧ ∀ k : ℕ, x (k + 1) ∈ prox[((c : EReal) • g)] (x k)

/-- The initial iterate of a proximal-point trajectory is its prescribed starting point. -/
theorem isTrajectory_zero
    {g : E → EReal} {x0 : E} {c : PosReal} {x : ℕ → E}
    (h : isTrajectory g x0 c x) : x 0 = x0 := h.1

/-- Each successor of a proximal-point trajectory belongs to the corresponding proximal set. -/
theorem isTrajectory_step
    {g : E → EReal} {x0 : E} {c : PosReal} {x : ℕ → E}
    (h : isTrajectory g x0 c x) (k : ℕ) :
    x (k + 1) ∈ prox[((c : EReal) • g)] (x k) := h.2 k

end

section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (g : E → EReal) [IsProperExtendedRealFunction g]
variable [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
variable (x0 : E) (c : PosReal)

/-- The point-valued proximal operator selects the unique point of the scaled proximal set. -/
def operator : E → E := fun x ↦ Classical.choose <| (by
  have hg_closed : LowerSemicontinuous g := Fact.out
  have hg_convex : is_convex_function g := Fact.out
  rcases scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex c with
    ⟨hg_scaled_proper, hg_scaled_closed, hg_scaled_convex⟩
  exact prox_eq_singleton_of_proper_closed_convex (((c : EReal) • g))
    hg_scaled_proper hg_scaled_closed hg_scaled_convex x : ∃ u : E, prox[((c : EReal) • g)] x = {u})

@[inherit_doc] scoped[ProximalPoint] notation:max "proxₚ[" c ", " g "]" => operator g c

/-- The proximal operator is characterized by the singleton scaled proximal set. -/
theorem operator_eq_singleton (x : E) :
    prox[((c : EReal) • g)] x = {proxₚ[c, g] x} := by
  simpa [operator] using (Classical.choose_spec <| (by
    have hg_closed : LowerSemicontinuous g := Fact.out
    have hg_convex : is_convex_function g := Fact.out
    rcases scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex c with
      ⟨hp, hc, hv⟩
    exact prox_eq_singleton_of_proper_closed_convex (((c : EReal) • g)) hp hc hv x :
      ∃ u : E, prox[((c : EReal) • g)] x = {u}))

/-- The proximal operator belongs to the scaled proximal set. -/
@[simp] theorem operator_mem (x : E) :
    proxₚ[c, g] x ∈ prox[((c : EReal) • g)] x := by
  rw [operator_eq_singleton]
  simp

/-- The proximal operator minimizes the Moreau penalized objective. -/
theorem operator_isMinOn (x : E) :
    IsMinOn (fun y : E ↦ g y + ((((1 / (2 * c) : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal))
      Set.univ (proxₚ[c, g] x) := by
  simpa [norm_sub_rev] using isMinOn_moreau_penalty_of_mem_scaled_prox (operator_mem g c x)

/-- The recursive proximal-point method starts at `x0` and applies the proximal operator. -/
def method : ℕ → E
  | 0 => x0
  | k + 1 => proxₚ[c, g] (method k)

/-- The recursive proximal-point method equals iteration of its one-step operator. -/
theorem method_eq_iterate :
    method g x0 c = fun k ↦ Nat.iterate (proxₚ[c, g]) k x0 := by
  funext k
  induction k with
  | zero => rfl
  | succ k hk => simp [method, hk, Function.iterate_succ_apply']

/-- The proximal-point method starts at `x0`. -/
@[simp] theorem method_zero : method g x0 c 0 = x0 := rfl

/-- The successor iterate is obtained by applying the proximal operator. -/
@[simp] theorem method_succ (k : ℕ) :
    method g x0 c (k + 1) = proxₚ[c, g] (method g x0 c k) := rfl

/-- The recursive proximal-point method is a proximal-point trajectory. -/
theorem method_isTrajectory : isTrajectory g x0 c (method g x0 c) := by
  refine ⟨rfl, ?_⟩
  intro k
  simpa using operator_mem g c (method g x0 c k)

end
end ProximalPoint

end
