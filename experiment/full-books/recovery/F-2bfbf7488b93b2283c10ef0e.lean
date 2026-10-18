import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2bfbf7488b93b2283c10ef0e







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open InnerProductSpace (toDualMap)
open Metric
open scoped Gradient

-- Chapter 7 owns the global `Λ[...]` parser. Use the Chapter 10 meaning only in this file.
local notation "Λ[" a "]" => primalCounterparts a

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "B" => closedBall (0 : E) 1

/- Example 13.10 lies in the Chapter 13 conditional-gradient / Chapter 10 unit-ball linear
optimization domain.

Domain sampling of the owner declarations shows:
- Chapter 10's `Λ[·]` is the source-facing owner for unit-ball linear minimization/maximization;
- `primalCounterparts_toDualMap_eq_singleton_normalized` is the Chapter 10 canonical singleton
  description of `Λ[toDualMap ℝ E a]` away from the zero case;
- `generalized_conditional_gradient_argmin` is the Chapter 13 owner for the linearized oracle;
- `S[·, ·](·)` is the canonical owner for the conditional-gradient gap value.

This file is therefore `bridge/view`: the only extra source-facing datum is the explicit oracle
point `-‖∇ f(x)‖⁻¹ ∇ f(x)`. The feasible set remains the canonical closed unit ball `B`, and the
example is organized by proving that this explicit point belongs to the existing Chapter 10 and
Chapter 13 owners rather than by introducing a parallel local direction definition. -/

-- Proof sketch: unfold `Λ[toDualMap ℝ E (-∇ f x)]`. The normalized negative gradient has norm `1`
-- when `∇ f x ≠ 0` and norm `0` when `∇ f x = 0`, so it is feasible for the unit ball. Its
-- pairing with `toDualMap ℝ E (-∇ f x)` is `‖∇ f x‖`, which is exactly the norm of that
-- functional because `toDualMap` is a linear isometry.
/-  The normalized negative gradient is a Chapter 10 primal counterpart of the functional
`toDualMap ℝ E (-∇ f(x))`, i.e. it is the canonical unit-ball linear-minimization point for the
negative gradient functional. -/

theorem recovered_0
    (f : E → ℝ) (x : E) :
    -((‖∇ f x‖)⁻¹ • ∇ f x) ∈ Λ[toDualMap ℝ E (-∇ f x)] := by
  first
  | exact _root_.neg_normalized_gradient_mem_primalCounterparts
  | exact _root_.neg_normalized_gradient_mem_primalCounterparts (f := f) (x := x)
  | solve | apply _root_.neg_normalized_gradient_mem_primalCounterparts <;> assumption

#print axioms recovered_0

theorem recovered_1
    {f : E → ℝ} {x p : E} :
    p ∈ generalized_conditional_gradient_argmin f (extendedIndicator B) x ↔
      p ∈ Λ[toDualMap ℝ E (-∇ f x)] := by
  first
  | exact _root_.mem_unit_ball_generalized_conditional_gradient_argmin_iff_mem_primalCounterparts
  | exact _root_.mem_unit_ball_generalized_conditional_gradient_argmin_iff_mem_primalCounterparts (f := f) (x := x) (p := p)
  | solve | apply _root_.mem_unit_ball_generalized_conditional_gradient_argmin_iff_mem_primalCounterparts <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → ℝ) (x : E) :
    -((‖∇ f x‖)⁻¹ • ∇ f x) ∈ generalized_conditional_gradient_argmin
      f (extendedIndicator B) x := by
  first
  | exact _root_.neg_normalized_gradient_mem_unit_ball_argmin
  | exact _root_.neg_normalized_gradient_mem_unit_ball_argmin (f := f) (x := x)
  | solve | apply _root_.neg_normalized_gradient_mem_unit_ball_argmin <;> assumption

#print axioms recovered_2

lemma recovered_3
    {f : E → ℝ} {x : E} :
    inner ℝ (∇ f x) ((‖∇ f x‖)⁻¹ • ∇ f x) = ‖∇ f x‖ := by
  first
  | exact _root_.inner_gradient_normalized_eq_norm
  | exact _root_.inner_gradient_normalized_eq_norm (f := f) (x := x)
  | solve | apply _root_.inner_gradient_normalized_eq_norm <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → ℝ) {x : E} (hx : x ∈ B) :
    S[f, extendedIndicator B](x) =
      ((inner ℝ (∇ f x) x + ‖∇ f x‖ : ℝ) : EReal) := by
  first
  | exact _root_.unit_ball_gap_eq_inner_gradient_add_norm
  | exact _root_.unit_ball_gap_eq_inner_gradient_add_norm (f := f) (x := x) (hx := hx)
  | solve | apply _root_.unit_ball_gap_eq_inner_gradient_add_norm <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → ℝ) (xk : E) (t : ℝ) :
    xk + t • (-((‖∇ f xk‖)⁻¹ • ∇ f xk) - xk) =
      (1 - t) • xk - t • ((‖∇ f xk‖)⁻¹ • ∇ f xk) := by
  first
  | exact _root_.unit_ball_generalized_conditional_gradient_update_eq
  | exact _root_.unit_ball_generalized_conditional_gradient_update_eq (f := f) (xk := xk) (t := t)
  | solve | apply _root_.unit_ball_generalized_conditional_gradient_update_eq <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_2bfbf7488b93b2283c10ef0e
