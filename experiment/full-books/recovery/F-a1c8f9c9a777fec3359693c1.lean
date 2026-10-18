import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_53
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a1c8f9c9a777fec3359693c1







-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {α : Type u} (C : Set α)

/- Example 6.53 is `bridge/view` in the chapter's Moreau-envelope/projection domain. The owner
stack already lives upstream:

- `M[μ, f]` from Definition 6.7,
- `δ_ C` from Definition 2.2,
- `prox_extendedIndicator_eq_projection_mapping` from Theorem 6.24,
- `projection_mapping_eq_singleton_of_nonempty_closed_convex` from Theorem 6.25,
- `infDist_eq_dist_metricProjection` from Proposition 3.12.

Accordingly, this file keeps only the source-facing Moreau-envelope formulas and a minimal bridge
showing that positive scaling does not change `δ_ C`. -/

/-  Positive scaling does not change the indicator `δ_ C` of a set `C`. -/

theorem recovered_0 (μ : PosReal) :
    (((μ : EReal) • δ_ C) : α → EReal) = δ_ C := by
  first
  | exact _root_.smul_extendedIndicator_eq
  | exact _root_.smul_extendedIndicator_eq (μ := μ)
  | solve | apply _root_.smul_extendedIndicator_eq <;> assumption

#print axioms recovered_0
end

section ProjectionFormula

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (C : Set E)

/-  For a nonempty closed convex set, the proximal mapping of any positive scaling of `δ_ C` is
the singleton containing the metric projection `P_C(x)`. -/

theorem recovered_1
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (μ : PosReal) (x : E) :
    prox[((μ : EReal) • δ_ C)] x = {Pp[C, hC_nonempty, hC_closed, hC_convex] x} := by
  first
  | exact _root_.prox_scaledExtendedIndicator_eq_singleton_metricProjection
  | exact _root_.prox_scaledExtendedIndicator_eq_singleton_metricProjection (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (μ := μ) (x := x)
  | solve | apply _root_.prox_scaledExtendedIndicator_eq_singleton_metricProjection <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (μ : PosReal) (x : E) :
    ((((1 / (2 * μ) : ℝ) * ‖x - Pp[C, hC_nonempty, hC_closed, hC_convex] x‖ ^ (2 : ℕ)) :
      ℝ) : EReal) =
      ((((1 / (2 * μ) : ℝ) * (Metric.infDist x C) ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.metricProjection_penalty_eq_quadratic_infDist
  | exact _root_.metricProjection_penalty_eq_quadratic_infDist (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (μ := μ) (x := x)
  | solve | apply _root_.metricProjection_penalty_eq_quadratic_infDist <;> assumption

#print axioms recovered_2

theorem recovered_3
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (μ : PosReal) (x : E) :
    M[μ, δ_ C] x =
      (δ_ C) (Pp[C, hC_nonempty, hC_closed, hC_convex] x) +
        ((((1 / (2 * μ) : ℝ) * ‖x - Pp[C, hC_nonempty, hC_closed, hC_convex] x‖ ^
          (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.moreau_envelope_extendedIndicator_eq_indicator_add_sq_dist
  | exact _root_.moreau_envelope_extendedIndicator_eq_indicator_add_sq_dist (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_extendedIndicator_eq_indicator_add_sq_dist <;> assumption

#print axioms recovered_3

theorem recovered_4
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (μ : PosReal) :
    M[μ, δ_ C] =
      fun x ↦ ((((1 / (2 * μ) : ℝ) * (Metric.infDist x C) ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.moreau_envelope_extendedIndicator_eq_half_sq_infDist
  | exact _root_.moreau_envelope_extendedIndicator_eq_half_sq_infDist (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (μ := μ)
  | solve | apply _root_.moreau_envelope_extendedIndicator_eq_half_sq_infDist <;> assumption

#print axioms recovered_4
end ProjectionFormula


end


end Recovery_F_a1c8f9c9a777fec3359693c1
