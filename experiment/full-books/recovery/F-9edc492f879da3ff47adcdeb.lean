import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_54
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9edc492f879da3ff47adcdeb






-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Example 6.54 is `bridge/view`. Domain sampling:
- `norm_penalty` from Example 6.19 is the source-facing owner for the penalty `x ↦ ‖x‖`;
- `M[μ, f]` from Definition 6.7 is the chapter owner for Moreau envelopes;
- `H[μ]` from Definition 6.8 is the source-facing owner for the Huber function;
- `moreau_envelope_eq_of_scaled_prox_eq_singleton` from Definition 6.7 is the canonical
  Moreau/prox bridge at the envelope owner.

The primitive data already lives upstream in those owners. The new content here is only the bridge
identifying the `EReal`-valued Moreau envelope of `norm_penalty 1` with the canonical Huber owner
after the ambient coercion from `ℝ` to `EReal`. The pointwise piecewise formula and the real-valued
`toReal` restatement are derived API, not primitive data for this file. Although one proof route
can pass through the inner-product-space proximal singleton from Example 6.19, the bridge
statements themselves only use the normed-space owner layer, so the public ambient assumptions are
kept at `[NormedSpace ℝ E]`. -/

/-  Helper for Example 6.54: on the quadratic Huber branch, the triangle inequality gives the
required lower bound for every penalized norm objective. -/

lemma recovered_0 (μ : PosReal) (x u : E) (hball : ‖x‖ ≤ μ) :
    ‖x‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) ≤ ‖u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
  first
  | exact _root_.quadratic_branch_le_penalized_norm
  | exact _root_.quadratic_branch_le_penalized_norm (μ := μ) (x := x) (u := u) (hball := hball)
  | solve | apply _root_.quadratic_branch_le_penalized_norm <;> assumption

#print axioms recovered_0

lemma recovered_1 (μ : PosReal) (x u : E) :
    ‖x‖ - (μ : ℝ) / 2 ≤ ‖u‖ + ‖x - u‖ ^ (2 : ℕ) / (2 * (μ : ℝ)) := by
  first
  | exact _root_.affine_branch_le_penalized_norm
  | exact _root_.affine_branch_le_penalized_norm (μ := μ) (x := x) (u := u)
  | solve | apply _root_.affine_branch_le_penalized_norm <;> assumption

#print axioms recovered_1

lemma recovered_2 (μ : PosReal) (x u : E) :
    ((H[μ] x : ℝ) : EReal) ≤
      norm_penalty 1 u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.huber_function_le_norm_penalty_penalized
  | exact _root_.huber_function_le_norm_penalty_penalized (μ := μ) (x := x) (u := u)
  | solve | apply _root_.huber_function_le_norm_penalty_penalized <;> assumption

#print axioms recovered_2

lemma recovered_3 (μ : PosReal) (x : E) :
    norm_penalty 1 ((1 - μ / max ‖x‖ μ) • x) +
      ((((1 / (2 * μ) : ℝ) * ‖x - ((1 - μ / max ‖x‖ μ) • x)‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        ((H[μ] x : ℝ) : EReal) := by
  first
  | exact _root_.norm_penalty_penalized_eq_huber_at_radial_candidate
  | exact _root_.norm_penalty_penalized_eq_huber_at_radial_candidate (μ := μ) (x := x)
  | solve | apply _root_.norm_penalty_penalized_eq_huber_at_radial_candidate <;> assumption

#print axioms recovered_3

lemma recovered_4 (μ : PosReal) (x : E) :
    ((H[μ] x : ℝ) : EReal) =
      if ‖x‖ ≤ μ then
        ((‖x‖ ^ (2 : ℕ) / (2 * μ) : ℝ) : EReal)
      else
        ((‖x‖ - μ / 2 : ℝ) : EReal) := by
  first
  | exact _root_.coe_huber_function_apply_piecewise
  | exact _root_.coe_huber_function_apply_piecewise (μ := μ) (x := x)
  | solve | apply _root_.coe_huber_function_apply_piecewise <;> assumption

#print axioms recovered_4

theorem recovered_5 (μ : PosReal) :
    M[μ, norm_penalty 1] = fun x : E ↦ ((H[μ] x : ℝ) : EReal) := by
  first
  | exact _root_.moreau_envelope_norm_penalty_eq_huber_function
  | exact _root_.moreau_envelope_norm_penalty_eq_huber_function (μ := μ)
  | solve | apply _root_.moreau_envelope_norm_penalty_eq_huber_function <;> assumption

#print axioms recovered_5

theorem recovered_6 (μ : PosReal) (x : E) :
    M[μ, norm_penalty 1] x =
      if ‖x‖ ≤ μ then
        ((‖x‖ ^ (2 : ℕ) / (2 * μ) : ℝ) : EReal)
      else
        ((‖x‖ - μ / 2 : ℝ) : EReal) := by
  first
  | exact _root_.moreau_envelope_norm_penalty_eq_piecewise
  | exact _root_.moreau_envelope_norm_penalty_eq_piecewise (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_norm_penalty_eq_piecewise <;> assumption

#print axioms recovered_6

theorem recovered_7 (μ : PosReal) :
    EReal.toReal ∘ M[μ, norm_penalty 1] = (H[μ] : E → ℝ) := by
  first
  | exact _root_.moreau_envelope_norm_penalty_toReal_eq_huber_function
  | exact _root_.moreau_envelope_norm_penalty_toReal_eq_huber_function (μ := μ)
  | solve | apply _root_.moreau_envelope_norm_penalty_toReal_eq_huber_function <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_9edc492f879da3ff47adcdeb
