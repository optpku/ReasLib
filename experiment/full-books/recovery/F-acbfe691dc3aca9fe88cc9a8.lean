import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_acbfe691dc3aca9fe88cc9a8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open Metric
open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Proposition 5.4 is a `bridge/view` item over the Chapter 2 owner
`euclidean_distance_potential`. Local Chapter 5 precedent identifies `is_l_smooth_on` as the
correct owner surface for the smoothness clause, and Proposition 3.12 supplies the gradient input
in the Euclidean (`[FiniteDimensional ℝ E]`) setting. This file therefore keeps the
projection-gradient identity together with the chapter-owner smoothness statement and its explicit
norm-inequality companion. -/

-- Proof sketch: rewrite `euclidean_distance_potential C` as
-- `x ↦ ‖x‖^2 / 2 - (Metric.infDist x C)^2 / 2`. The gradient of the quadratic term is `x`, while
-- Proposition 3.12 identifies the gradient of the distance-squared term with `x - P_C(x)`.
-- Subtracting the two gradients gives `P_C(x)`.
/-  The half squared norm `x ↦ ‖x‖² / 2` has gradient witness `x` at every point of a real inner
product space. -/

theorem recovered_0 (x : E) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 / 2) x x := by
  first
  | exact _root_.hasGradientAt_half_squared_norm_div_two
  | exact _root_.hasGradientAt_half_squared_norm_div_two (x := x)
  | solve | apply _root_.hasGradientAt_half_squared_norm_div_two <;> assumption

#print axioms recovered_0

@[simp] theorem recovered_1 (x : E) :
    ∇ (fun y : E ↦ ‖y‖ ^ 2 / 2) x = x := by
  first
  | exact _root_.gradient_half_squared_norm_div_two
  | exact _root_.gradient_half_squared_norm_div_two (x := x)
  | solve | apply _root_.gradient_half_squared_norm_div_two <;> assumption

#print axioms recovered_1
variable [FiniteDimensional ℝ E]

section ProjectionGradient

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

local notation "P" => projectionPoint C hC_nonempty hC_closed hC_convex

/-  Owner form for Proposition 5.4 (1): the Chapter 2 potential
`x ↦ (‖x‖² - d_C(x)²) / 2` has gradient witness `P_C(x)` at every point. -/

theorem recovered_2 (x : E) :
    HasGradientAt (euclidean_distance_potential C) (P x) x := by
  first
  | exact _root_.hasGradientAt_euclidean_distance_potential
  | exact _root_.hasGradientAt_euclidean_distance_potential (x := x)
  | solve | apply _root_.hasGradientAt_euclidean_distance_potential <;> assumption

#print axioms recovered_2

theorem recovered_3 (x : E) :
    ∇ (euclidean_distance_potential C) x = P x := by
  first
  | exact _root_.gradient_euclidean_distance_potential_eq_metricProjection
  | exact _root_.gradient_euclidean_distance_potential_eq_metricProjection (x := x)
  | solve | apply _root_.gradient_euclidean_distance_potential_eq_metricProjection <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    is_l_smooth_on (euclidean_distance_potential C) Set.univ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_4.0.euclidean_distance_potential_is_l_smooth_of_nonempty_closed")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_4.0.euclidean_distance_potential_is_l_smooth_of_nonempty_closed") (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_4.0.euclidean_distance_potential_is_l_smooth_of_nonempty_closed") <;> assumption

#print axioms recovered_4
end ProjectionGradient

-- Proof sketch: if `C = ∅`, then `euclidean_distance_potential C = x ↦ ‖x‖² / 2`, whose gradient
-- is the identity. Otherwise pass to `closure C`: `Metric.infDist` is unchanged by closure, while
-- `closure C` is nonempty, closed, and convex, so the nonempty closed case above applies.
/-  Proposition 5.4 (2): for a convex set `C` in a Euclidean space,
`euclidean_distance_potential C` is globally `1`-smooth. This removes the source's redundant
nonempty/closed hypotheses, since `d_C = d_closure C` and the empty-set case is just the half
squared norm. -/

theorem recovered_5 (C : Set E) (hC_convex : Convex ℝ C) :
    is_l_smooth_on (euclidean_distance_potential C) Set.univ 1 := by
  first
  | exact _root_.euclidean_distance_potential_is_l_smooth_on
  | exact _root_.euclidean_distance_potential_is_l_smooth_on (C := C) (hC_convex := hC_convex)
  | solve | apply _root_.euclidean_distance_potential_is_l_smooth_on <;> assumption

#print axioms recovered_5

theorem recovered_6
    (C : Set E) (hC_convex : Convex ℝ C) (x y : E) :
    ‖∇ (euclidean_distance_potential C) x - ∇ (euclidean_distance_potential C) y‖ ≤ ‖x - y‖ := by
  first
  | exact _root_.norm_gradient_euclidean_distance_potential_sub_le
  | exact _root_.norm_gradient_euclidean_distance_potential_sub_le (C := C) (hC_convex := hC_convex) (x := x) (y := y)
  | solve | apply _root_.norm_gradient_euclidean_distance_potential_sub_le <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_acbfe691dc3aca9fe88cc9a8
