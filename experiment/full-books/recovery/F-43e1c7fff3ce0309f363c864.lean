import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_43e1c7fff3ce0309f363c864





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

open scoped BigOperators

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/- `prompt_add/` is absent in this workspace, so the statement design is sampled directly from the
nearby Chapter 13 one-space conditional-gradient owners and the Chapter 11 block-optimization API.
The owner abstractions are:

- Chapter 10's `composite_model_objective` for the block linearized objective
  `v ↦ ⟪v, ∇_i f(x)⟫ + g_i(v)`;
- Chapter 8's `unconstrained_problem_solutions` for the source-facing block argmin set;
- the generalized Chapter 13 gap pattern "subproblem value at `x_i` minus subproblem value at
  `v`", specialized blockwise;
- the finite sum owner `∑ i` for the total block norm `S(x)`.

This item is `source-facing`: the source chooses blockwise minimizers `p_i(x)`, but that choice is
not canonical. The public API therefore keeps the canonical argmin set and supremum gap as owners,
and records any chosen block oracle separately through an explicit selection predicate. -/

/-  The `i`-th block linearized subproblem at `x`, namely
`v ↦ ⟪v, ∇_i f(x)⟫ + g_i(v)`. This is the Chapter 10 composite objective specialized to the
block-affine term `v ↦ ⟪v, ∇_i f(x)⟫`. -/

abbrev recovered_0
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) : Ei i → EReal :=
  composite_model_objective
    (fun v ↦ ((inner ℝ v (block_gradient i x) : ℝ) : EReal))
    (g i)

-- Proof sketch: unfold `partial_conditional_gradient_subproblem`; evaluation at `v` is exactly
-- the displayed one-block linearized objective value.
/-  Evaluating the `i`-th block linearized subproblem at `v` gives
`⟪v, ∇_i f(x)⟫ + g_i(v)`. -/

example : @recovered_0 = @_root_.partial_conditional_gradient_subproblem := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) (v : Ei i) :
    partial_conditional_gradient_subproblem g block_gradient x i v =
      ((inner ℝ v (block_gradient i x) : ℝ) : EReal) + g i v := by
  first
  | exact _root_.partial_conditional_gradient_subproblem_apply
  | exact _root_.partial_conditional_gradient_subproblem_apply (g := g) (block_gradient := block_gradient) (x := x) (i := i) (v := v)
  | solve | apply _root_.partial_conditional_gradient_subproblem_apply <;> assumption

#print axioms recovered_1

abbrev recovered_2
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) : Set (Ei i) :=
  unconstrained_problem_solutions (partial_conditional_gradient_subproblem g block_gradient x i)

-- Proof sketch: `partial_conditional_gradient_argmin` is exactly the Chapter 8 unconstrained
-- solution-set owner applied to the `i`-th block subproblem.
/-  The Chapter 13 block argmin set is exactly the Chapter 8 unconstrained solution set of the
`i`-th block linearized subproblem. -/

example : @recovered_2 = @_root_.partial_conditional_gradient_argmin := rfl
#print axioms recovered_2

theorem recovered_3
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) :
    partial_conditional_gradient_argmin g block_gradient x i =
      unconstrained_problem_solutions
        (partial_conditional_gradient_subproblem g block_gradient x i) := by
  first
  | exact _root_.partial_conditional_gradient_argmin_def
  | exact _root_.partial_conditional_gradient_argmin_def (g := g) (block_gradient := block_gradient) (x := x) (i := i)
  | solve | apply _root_.partial_conditional_gradient_argmin_def <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : (j : ι) → Ei j} {i : ι} {v : Ei i} :
    v ∈ partial_conditional_gradient_argmin g block_gradient x i ↔
      IsMinOn (partial_conditional_gradient_subproblem g block_gradient x i) Set.univ v := by
  first
  | exact _root_.mem_partial_conditional_gradient_argmin_iff
  | exact _root_.mem_partial_conditional_gradient_argmin_iff (g := g) (block_gradient := block_gradient) (x := x) (i := i) (v := v)
  | solve | apply _root_.mem_partial_conditional_gradient_argmin_iff <;> assumption

#print axioms recovered_4

def recovered_5
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) : Ei i → EReal :=
  fun v ↦
    partial_conditional_gradient_subproblem g block_gradient x i (x i) -
      partial_conditional_gradient_subproblem g block_gradient x i v

-- Proof sketch: unfold `partial_conditional_gradient_gap_objective` and
-- `partial_conditional_gradient_subproblem`, then regroup the constant term
-- `⟪∇_i f(x), x_i⟫ + g_i(x_i)` against `⟪v, ∇_i f(x)⟫ + g_i(v)` to obtain the displayed gap
-- formula.
/-  Evaluating the `i`-th block gap objective at `v` gives
`⟪∇_i f(x), x_i - v⟫ + g_i(x_i) - g_i(v)`. -/

example : @recovered_5 = @_root_.partial_conditional_gradient_gap_objective := rfl
#print axioms recovered_5

theorem recovered_6
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) (v : Ei i) :
    partial_conditional_gradient_gap_objective g block_gradient x i v =
      ((inner ℝ (block_gradient i x) (x i - v) : ℝ) : EReal) + g i (x i) - g i v := by
  first
  | exact _root_.partial_conditional_gradient_gap_objective_apply
  | exact _root_.partial_conditional_gradient_gap_objective_apply (g := g) (block_gradient := block_gradient) (x := x) (i := i) (v := v)
  | solve | apply _root_.partial_conditional_gradient_gap_objective_apply <;> assumption

#print axioms recovered_6

def recovered_7
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) : EReal :=
  sSup (Set.range (partial_conditional_gradient_gap_objective g block_gradient x i))

/- Block-specific notation for the `i`-th conditional-gradient quantity `S_i(x)`.
The `S[...]` spelling is already the public one-space notation from Text 13.2, so the block
variant uses a distinct parser token and can be imported together with that owner. -/

example : @recovered_7 = @_root_.partial_conditional_gradient_norm := rfl
#print axioms recovered_7

-- Proof sketch: unfold `partial_conditional_gradient_norm`; this is exactly the order-theoretic
-- supremum form of the textbook maximization problem defining `S_i(x)`.
/-  The partial conditional-gradient norm is the supremum of the values of the block gap objective
over all block search points. -/

theorem recovered_8
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) (i : ι) :
    Sᵇ[g, block_gradient; i](x) =
      sSup (Set.range (partial_conditional_gradient_gap_objective g block_gradient x i)) := by
  first
  | exact _root_.partial_conditional_gradient_norm_eq_sSup_gap_objective
  | exact _root_.partial_conditional_gradient_norm_eq_sSup_gap_objective (g := g) (block_gradient := block_gradient) (x := x) (i := i)
  | solve | apply _root_.partial_conditional_gradient_norm_eq_sSup_gap_objective <;> assumption

#print axioms recovered_8

lemma recovered_9
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : (j : ι) → Ei j} {i : ι} {y z : Ei i}
    (hzy :
      partial_conditional_gradient_subproblem g block_gradient x i z ≤
        partial_conditional_gradient_subproblem g block_gradient x i y) :
    partial_conditional_gradient_gap_objective g block_gradient x i y ≤
      partial_conditional_gradient_gap_objective g block_gradient x i z := by
  first
  | exact _root_.partial_conditional_gradient_gap_objective_le_of_subproblem_le
  | exact _root_.partial_conditional_gradient_gap_objective_le_of_subproblem_le (g := g) (block_gradient := block_gradient) (x := x) (i := i) (y := y) (z := z) (hzy := hzy)
  | solve | apply _root_.partial_conditional_gradient_gap_objective_le_of_subproblem_le <;> assumption

#print axioms recovered_9

theorem recovered_10
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : (j : ι) → Ei j} {i : ι} {v : Ei i}
    (hv : v ∈ partial_conditional_gradient_argmin g block_gradient x i) :
    IsGreatest (Set.range (partial_conditional_gradient_gap_objective g block_gradient x i))
      (partial_conditional_gradient_gap_objective g block_gradient x i v) := by
  first
  | exact _root_.partial_conditional_gradient_gap_objective_isGreatest_of_mem_argmin
  | exact _root_.partial_conditional_gradient_gap_objective_isGreatest_of_mem_argmin (g := g) (block_gradient := block_gradient) (x := x) (i := i) (v := v) (hv := hv)
  | solve | apply _root_.partial_conditional_gradient_gap_objective_isGreatest_of_mem_argmin <;> assumption

#print axioms recovered_10

theorem recovered_11
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : (j : ι) → Ei j} {i : ι} {v : Ei i}
    (hv : v ∈ partial_conditional_gradient_argmin g block_gradient x i) :
    Sᵇ[g, block_gradient; i](x) =
      partial_conditional_gradient_gap_objective g block_gradient x i v := by
  first
  | exact _root_.partial_conditional_gradient_norm_eq_of_mem_argmin
  | exact _root_.partial_conditional_gradient_norm_eq_of_mem_argmin (g := g) (block_gradient := block_gradient) (x := x) (i := i) (v := v) (hv := hv)
  | solve | apply _root_.partial_conditional_gradient_norm_eq_of_mem_argmin <;> assumption

#print axioms recovered_11
section

variable [Fintype ι]

/-  The total block conditional-gradient norm `S(x)` is the sum of the partial norms `S_i(x)` over
all blocks. -/

def recovered_12
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) : EReal :=
  ∑ i : ι, partial_conditional_gradient_norm g block_gradient x i

/- Block-specific notation for the total conditional-gradient quantity `S(x)`. -/

example : @recovered_12 = @_root_.block_conditional_gradient_norm := rfl
#print axioms recovered_12

-- Proof sketch: unfold `block_conditional_gradient_norm`; the owner is definitionally the finite
-- sum of the blockwise norms.
/-  Expanding the total block conditional-gradient norm gives the sum of the partial norms
`∑ i, S_i(x)`. -/

theorem recovered_13
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (x : (j : ι) → Ei j) :
    Sᵇ[g, block_gradient](x) =
      ∑ i : ι, Sᵇ[g, block_gradient; i](x) := by
  first
  | exact _root_.block_conditional_gradient_norm_eq_sum
  | exact _root_.block_conditional_gradient_norm_eq_sum (g := g) (block_gradient := block_gradient) (x := x)
  | solve | apply _root_.block_conditional_gradient_norm_eq_sum <;> assumption

#print axioms recovered_13
end

/-  A partial conditional-gradient selection chooses, for every block `i` and point `x`, one
minimizer of the `i`-th block linearized subproblem. -/

def recovered_14
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (selection : (i : ι) → ((j : ι) → Ei j) → Ei i) : Prop :=
  ∀ (i : ι) (x : (j : ι) → Ei j),
    selection i x ∈ partial_conditional_gradient_argmin g block_gradient x i

-- Proof sketch: apply `partial_conditional_gradient_norm_eq_of_mem_argmin` to the selected block
-- point `selection i x`, using the defining property of `IsPartialConditionalGradientSelection`.
/-  A chosen partial conditional-gradient selection realizes each partial norm `S_i(x)` as the gap
value at the selected point `p_i(x)`. -/

example : @recovered_14 = @_root_.IsPartialConditionalGradientSelection := rfl
#print axioms recovered_14

theorem recovered_15
    {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {selection : (i : ι) → ((j : ι) → Ei j) → Ei i}
    (hselection : IsPartialConditionalGradientSelection g block_gradient selection)
    (x : (j : ι) → Ei j) (i : ι) :
    Sᵇ[g, block_gradient; i](x) =
      partial_conditional_gradient_gap_objective g block_gradient x i (selection i x) := by
  first
  | exact _root_.partial_conditional_gradient_norm_eq_of_selection
  | exact _root_.partial_conditional_gradient_norm_eq_of_selection (g := g) (block_gradient := block_gradient) (selection := selection) (hselection := hselection) (x := x) (i := i)
  | solve | apply _root_.partial_conditional_gradient_norm_eq_of_selection <;> assumption

#print axioms recovered_15
end


end


end Recovery_F_43e1c7fff3ce0309f363c864
