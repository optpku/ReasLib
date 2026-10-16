import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Algorithm_14_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f5d36dce8835dc21fb43fcfa




-- Declarations for this item will be appended below by the statement pipeline.

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}

/- `prompt_add/` is absent in this workspace, so the statement design is sampled directly from the
nearby block-coordinate files. Algorithm 14.1 is `source-facing`: it gives a cyclic block
minimization rule with nonunique per-block argmin choices, so the public owner should be a
trajectory predicate rather than a recursively chosen update map.

Domain sampling against the local API identifies the relevant canonical owners:
- `effective_domain` for the initialization clause `x⁰ ∈ dom(F)`;
- `IsMinOn` for each blockwise argmin condition; and
- `Function.update` for inserting the current block candidate into the old iterate while keeping
  the later blocks fixed.

To preserve the Gauss-Seidel ordering of the algorithm, the block objective at index `i` is stated
against the mixed state that uses the already updated blocks from `x^(k+1)` before `i`, the
candidate value `x_i`, and the old blocks from `x^k` after `i`. -/

/-  The mixed block state used in the `i`-th alternating-minimization subproblem: blocks strictly
before `i` come from the next outer iterate `xNext`, the `i`-th block is the candidate value
`xi`, and blocks from `i + 1` onward remain those of the current iterate `xk`. -/

def recovered_0
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) : (j : Fin p) → Ei j :=
  fun j ↦ if j.1 < i.1 then xNext j else Function.update xk i xi j

-- Proof sketch: unfold `alternating_minimization_partial_state`; at the updated block `i`, the
-- inequality `i.1 < i.1` is false, so the value is read from `Function.update xk i xi`, which is
-- definitionally `xi`.
/-  At the active block, `alternating_minimization_partial_state xk xNext i xi` takes the candidate
value `xi`. -/

example : @recovered_0 = @_root_.alternating_minimization_partial_state := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xNext i xi i = xi := by
  first
  | exact _root_.alternating_minimization_partial_state_apply_self
  | exact _root_.alternating_minimization_partial_state_apply_self (xk := xk) (xNext := xNext) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_partial_state_apply_self <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xk i xi = Function.update xk i xi := by
  first
  | exact _root_.alternating_minimization_partial_state_base
  | exact _root_.alternating_minimization_partial_state_base (xk := xk) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_partial_state_base <;> assumption

#print axioms recovered_2

def recovered_3
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) : Ei i → EReal :=
  fun xi ↦ F (alternating_minimization_partial_state xk xNext i xi)

-- Proof sketch: unfold `alternating_minimization_block_objective`; evaluation at `xi` is exactly
-- `F` applied to the mixed block state used in the `i`-th subproblem.
/-  Evaluating the `i`-th alternating-minimization block objective at `xi` applies `F` to the
corresponding mixed block state. -/

example : @recovered_3 = @_root_.alternating_minimization_block_objective := rfl
#print axioms recovered_3

@[simp] theorem recovered_4
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xNext i xi =
      F (alternating_minimization_partial_state xk xNext i xi) := by
  first
  | exact _root_.alternating_minimization_block_objective_apply
  | exact _root_.alternating_minimization_block_objective_apply (F := F) (xk := xk) (xNext := xNext) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_block_objective_apply <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (F : ((i : Fin p) → Ei i) → EReal) (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xk i xi = F (Function.update xk i xi) := by
  first
  | exact _root_.alternating_minimization_block_objective_base_apply
  | exact _root_.alternating_minimization_block_objective_base_apply (F := F) (xk := xk) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_block_objective_base_apply <;> assumption

#print axioms recovered_5


instance recovered_7
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    [h : is_alternating_minimization_trajectory F x] :
    Fact (x 0 ∈ effective_domain F) where
  out := h.zero_mem_effective_domain

-- Proof sketch: extract the initialization clause from the first conjunct of
-- `is_alternating_minimization_trajectory F x`.
/-  An alternating-minimization trajectory starts from a point of `dom(F)`. -/

example : @recovered_7 = @_root_.alternating_minimization_trajectory_zero_fact := rfl
#print axioms recovered_7

@[simp] theorem recovered_8
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) :
    x 0 ∈ effective_domain F := by
  first
  | exact _root_.is_alternating_minimization_trajectory_zero
  | exact _root_.is_alternating_minimization_trajectory_zero (F := F) (x := x) (h := h)
  | solve | apply _root_.is_alternating_minimization_trajectory_zero <;> assumption

#print axioms recovered_8

theorem recovered_9
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) (k : ℕ) (i : Fin p) :
    IsMinOn
      (alternating_minimization_block_objective F (x k) (x (k + 1)) i)
      Set.univ
      (x (k + 1) i) := by
  first
  | exact _root_.is_alternating_minimization_trajectory_step
  | exact _root_.is_alternating_minimization_trajectory_step (F := F) (x := x) (h := h) (k := k) (i := i)
  | solve | apply _root_.is_alternating_minimization_trajectory_step <;> assumption

#print axioms recovered_9
end



end Recovery_F_f5d36dce8835dc21fb43fcfa
