import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_43
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e3a9db0c8163746aaee9a464







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open Metric
open AffineMap

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Lemma 6.43 is `source-facing` in the Chapter 6 proximal-operator API: the textbook computes the
proximal operator of the distance penalty to a nonempty closed convex set. Domain sampling uses the
 project complete-subset bridge `metricProjectionOfComplete`, its ray identity
`metricProjection_add_smul_sub_metricProjection_eq`, and the canonical affine owner
`AffineMap.lineMap`. The main theorem is `source-facing`, while `metricProjectionOfComplete` is
the point-projection `bridge/view` owner for complete subsets and the older `Pp[...]` notation is
only a separate `bridge/view`.
The primitive data are the set `C`, its nonempty/complete/convex hypotheses, the scalar `lam`, and
the base point `x`; the explicit projected point and affine combination are derived API and should
be stated directly through those owners. -/

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_complete : IsComplete C)
    (hC_convex : Convex ℝ C)

local notation "P" => metricProjectionOfComplete C hC_nonempty hC_complete hC_convex

-- Proof sketch: apply the second prox theorem to `f = fun y ↦ ((lam * infDist y C : ℝ) : EReal)`.
-- Proof sketch: the distance-penalty proximal objective is controlled by the residual
-- `y - P y`. The candidate point is obtained by applying the earlier norm-penalty shrinkage
-- formula to the residual `x - P x`, then translating back from `P x`. A projection-ray lemma
-- keeps `P x` as the projection of that candidate, and a lower-bound decomposition introduces a
-- nonnegative defect term measuring the motion of the projection point from `P x` to `P y`.

/-  Helper for Lemma 6.43: points on the ray leaving `P x` in the direction of `x - P x`
keep the same metric projection onto `C`. -/

theorem recovered_0
    (x : E) (t : ℝ) (ht : 0 ≤ t) :
    P ((P x : E) + t • (x - P x)) = P x := by
  first
  | exact _root_.metricProjection_eq_along_projection_ray
  | exact _root_.metricProjection_eq_along_projection_ray (x := x) (t := t) (ht := ht)
  | solve | apply _root_.metricProjection_eq_along_projection_ray <;> assumption

#print axioms recovered_0

theorem recovered_1
    (lam : ℝ) (x y : E) :
    (lam * ‖y - P y‖ : ℝ)
        + (1 / 2 : ℝ) * ‖(y - P y) - (x - P x)‖ ^ 2
        + (1 / 2 : ℝ) * ‖((P y : E) - P x)‖ ^ 2
      ≤
      (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  first
  | exact _root_.infDist_prox_objective_lower_bound_by_projection_residual
  | exact _root_.infDist_prox_objective_lower_bound_by_projection_residual (lam := lam) (x := x) (y := y)
  | solve | apply _root_.infDist_prox_objective_lower_bound_by_projection_residual <;> assumption

#print axioms recovered_1

theorem recovered_2
    (lam : ℝ) (x : E) :
    (P x : E) + (1 - lam / max ‖x - P x‖ lam) • (x - P x) =
      if lam < infDist x C then
        lineMap x (P x) (lam / infDist x C)
      else
        P x := by
  first
  | exact _root_.distance_prox_candidate_eq_piecewise_target
  | exact _root_.distance_prox_candidate_eq_piecewise_target (lam := lam) (x := x)
  | solve | apply _root_.distance_prox_candidate_eq_piecewise_target <;> assumption

#print axioms recovered_2

theorem recovered_3
    (lam : ℝ) (hlam : 0 ≤ lam) (x : E) :
    prox[fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)] x =
      {if lam < infDist x C then
        lineMap x (P x) (lam / infDist x C)
      else
        P x} := by
  first
  | exact _root_.prox_infDist_eq_singleton_piecewise_metricProjection
  | exact _root_.prox_infDist_eq_singleton_piecewise_metricProjection (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_infDist_eq_singleton_piecewise_metricProjection <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_e3a9db0c8163746aaee9a464
