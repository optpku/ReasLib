import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_26
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_064183115c2950d65d43c56c







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- `prompt_add/` is absent in this workspace, so the statement design is sampled directly from the
nearby Chapter 13 owners and the Chapter 13 strong-convexity owner file.

This item is `source-facing`: it is a lower bound for the constrained Frank-Wolfe gap in the
strongly convex feasible-set regime. The owner abstractions already present in the project are:

- `Set.StrongConvex` from Definition 13.22 for the primitive strong-convex geometry of `C`,
  together with the source-facing positivity clause `0 < σ`;
- `generalized_conditional_gradient_argmin`, specialized to `g = extendedIndicator C`, for the
  chosen feasible linear minimizer;
- `generalized_conditional_gradient_norm`, written `S`, for the chapter gap quantity.
- `generalized_conditional_gradient_gap_ge_objective_gap` from Lemma 13.12 as the nearby gradient
  style check: once a statement speaks about `∇ (fun y ↦ (f y).toReal) x`, it should carry an
  explicit differentiability hypothesis at `x`.

Primitive data versus derived API:

- primitive data: `hσ : 0 < σ`, `hC : Set.StrongConvex C σ`, the base point `x : C`, the
  differentiability hypothesis at `x`, the norm lower bound `δ ≤ ‖∇ f₀ x‖`, and the chosen argmin
  witness `px`;
- derived API: feasibility nonemptiness is already supplied by `x : C`, so the stronger wrapper
  `Set.StronglyConvexWith C σ` is unnecessary here, while the constrained gap value itself remains
  the canonical owner `S[f₀, extendedIndicator C](x)`.

Accordingly, the main statement is written directly on the primitive strong-convex owner
`Set.StrongConvex C σ`, the explicit differentiability and gradient lower-bound data at `x`, and a
single pointwise argmin witness, without importing the full Assumption 13.25 package or
introducing any new wrapper around the constrained conditional-gradient data. -/

section

variable
  {f : E → EReal} {C : Set E} {σ δ : ℝ}

local notation "f₀" => fun y ↦ EReal.toReal (f y)

/- The proof follows the textbook midpoint-perturbation route. The helper lemmas below keep the
`EReal`/indicator rewrite, the feasible-minimizer inequality, the strong-convexity midpoint
inclusion, and the final inner-product normalization separate so the main proof stays close to the
source calculation. -/

/-  Helper for Lemma 13.26: at a constrained argmin point, the canonical Chapter 13 gap rewrites
to the real inner product `⟪∇f(x), x - px⟫`. -/

lemma recovered_0
    (x : C)
    {px : E}
    (hp : px ∈ generalized_conditional_gradient_argmin f₀ (extendedIndicator C) x) :
    (S[f₀, extendedIndicator C](x)).toReal =
      inner ℝ (∇ f₀ x) ((x : E) - px) := by
  first
  | exact _root_.constrained_gap_eq_inner
  | exact _root_.constrained_gap_eq_inner (x := x) (px := px) (hp := hp)
  | solve | apply _root_.constrained_gap_eq_inner <;> assumption

#print axioms recovered_0

lemma recovered_1
    (x : C)
    {px z : E}
    (hp : px ∈ generalized_conditional_gradient_argmin f₀ (extendedIndicator C) x)
    (hz : z ∈ C) :
    inner ℝ (∇ f₀ x) px ≤ inner ℝ (∇ f₀ x) z := by
  first
  | exact _root_.argmin_inner_le_of_feasible
  | exact _root_.argmin_inner_le_of_feasible (x := x) (px := px) (z := z) (hp := hp) (hz := hz)
  | solve | apply _root_.argmin_inner_le_of_feasible <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hσ : 0 < σ)
    (g : E)
    {d2 : ℝ}
    (hd2 : 0 ≤ d2) :
    ‖(((σ / 8) * (d2 / ‖g‖)) • g)‖ ≤ (σ / 8) * d2 := by
  first
  | exact _root_.gradient_perturbation_norm_le_quadratic_radius
  | exact _root_.gradient_perturbation_norm_le_quadratic_radius (hσ := hσ) (g := g) (d2 := d2) (hd2 := hd2)
  | solve | apply _root_.gradient_perturbation_norm_le_quadratic_radius <;> assumption

#print axioms recovered_2

lemma recovered_3
    (hσ : 0 < σ)
    (hC : Set.StrongConvex C σ)
    (x : C)
    {px : E}
    (hpxC : px ∈ C) :
    ((1 / 2 : ℝ) • (x : E) + (1 - (1 / 2 : ℝ)) • px) -
        (((σ / 8) * (‖((x : E) - px)‖ ^ (2 : ℕ) / ‖∇ f₀ x‖)) • ∇ f₀ x) ∈ C := by
  first
  | exact _root_.strong_convex_midpoint_gradient_perturbation_mem
  | exact _root_.strong_convex_midpoint_gradient_perturbation_mem (hσ := hσ) (hC := hC) (x := x) (px := px) (hpxC := hpxC)
  | solve | apply _root_.strong_convex_midpoint_gradient_perturbation_mem <;> assumption

#print axioms recovered_3

lemma recovered_4
    (σ : ℝ)
    (g : E)
    {d2 : ℝ} :
    2 * inner ℝ g ((((σ / 8) * (d2 / ‖g‖)) : ℝ) • g) =
      (σ / 4) * ‖g‖ * d2 := by
  first
  | exact _root_.gradient_perturbation_inner_eq_quadratic
  | exact _root_.gradient_perturbation_inner_eq_quadratic (σ := σ) (g := g) (d2 := d2)
  | solve | apply _root_.gradient_perturbation_inner_eq_quadratic <;> assumption

#print axioms recovered_4

lemma recovered_5
    (x y : E) :
    ((1 / 2 : ℝ) • x + (1 - (1 / 2 : ℝ)) • y) - y =
      (1 / 2 : ℝ) • (x - y) := by
  first
  | exact _root_.midpoint_sub_eq_half_sub
  | exact _root_.midpoint_sub_eq_half_sub (x := x) (y := y)
  | solve | apply _root_.midpoint_sub_eq_half_sub <;> assumption

#print axioms recovered_5

theorem recovered_6
    (hσ : 0 < σ)
    (hC : Set.StrongConvex C σ)
    (x : C)
    (hx_diff : DifferentiableAt ℝ f₀ x)
    (hδ : δ ≤ ‖∇ f₀ x‖)
    (px : E)
    (hp : px ∈ generalized_conditional_gradient_argmin f₀ (extendedIndicator C) x) :
    (S[f₀, extendedIndicator C](x)).toReal ≥
      (σ * δ / 4) * ‖x - px‖ ^ (2 : ℕ) := by
  first
  | exact _root_.constrained_gap_ge_quadratic
  | exact _root_.constrained_gap_ge_quadratic (hσ := hσ) (hC := hC) (x := x) (hx_diff := hx_diff) (hδ := hδ) (px := px) (hp := hp)
  | solve | apply _root_.constrained_gap_ge_quadratic <;> assumption

#print axioms recovered_6
end

end


end


end Recovery_F_064183115c2950d65d43c56c
