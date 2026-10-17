import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Algorithm_14_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6825c7af124a394946e595f8




-- Declarations for this item will be appended below by the statement pipeline.

universe w

noncomputable section

section

variable {E1 E2 : Type w}

-- `lean_leansearch` is unavailable in this agent environment; this repair follows the local
-- Chapter 14 API already present in the workspace.
/- `prompt_add/` is absent in this workspace, so the statement design is sampled directly from the
nearby Chapter 14 alternating-minimization files.

Algorithm 14.8 is `source-facing`: it gives a two-block Gauss-Seidel minimization scheme with a
derived half-step state `x^{k+1/2} = (x_1^{k+1}, x_2^k)`. Domain sampling against the Chapter 14
API shows the following owner split.
- `core/canonical`: `alternating_minimization_block_objective` and
  `is_alternating_minimization_trajectory` from Algorithm 14.1;
- `source-facing`: the product-space objective `f(x₁, x₂) + g₁(x₁) + g₂(x₂)`, the two slice
  objectives, and the half-step state `(x₁^{k+1}, x₂^k)`;
- `bridge/view`: the identification of a pair `(x₁, x₂)` with a dependent `Fin 2` block vector.

Accordingly, this file keeps the pair-valued source-facing helpers and the textbook two-block
trajectory clauses as primitive public data. As in the nearby Algorithm 14.2 API, effective-domain
membership is not primitive trajectory data here; it is a separate bridge hypothesis used only to
recover the canonical Algorithm 14.1 `Fin 2` trajectory. The only additional bridge data needed
is therefore the canonical `Fin 2` dependent-family view of a pair. -/

/-  The dependent `Fin 2` block family underlying the two-block product space `E₁ × E₂`. -/

abbrev recovered_0
    (E1 E2 : Type w) : Fin 2 → Type w :=
  Fin.cases E1 (fun _ ↦ E2)

/-  The canonical `Fin 2` block-vector view of a pair `(x₁, x₂)`. -/

example : @recovered_0 = @_root_.two_block_alternating_minimization_space := rfl
#print axioms recovered_0

abbrev recovered_1
    (x1 : E1) (x2 : E2) :
    (i : Fin 2) → two_block_alternating_minimization_space E1 E2 i :=
  Fin.cases x1 (fun _ ↦ x2)

/-  The coordinate view of pair iterates as a `Fin 2` alternating-minimization trajectory. -/

example : @recovered_1 = @_root_.two_block_alternating_minimization_state := rfl
#print axioms recovered_1

def recovered_2
    (x1 : ℕ → E1) (x2 : ℕ → E2) :
    ℕ → (i : Fin 2) → two_block_alternating_minimization_space E1 E2 i :=
  fun k ↦ two_block_alternating_minimization_state (x1 k) (x2 k)


example : @recovered_2 = @_root_.two_block_alternating_minimization_block_iterate := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_state x1 x2 0 = x1 := by
  first
  | exact _root_.two_block_alternating_minimization_state_zero
  | exact _root_.two_block_alternating_minimization_state_zero (x1 := x1) (x2 := x2)
  | solve | apply _root_.two_block_alternating_minimization_state_zero <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_state x1 x2 1 = x2 := by
  first
  | exact _root_.two_block_alternating_minimization_state_one
  | exact _root_.two_block_alternating_minimization_state_one (x1 := x1) (x2 := x2)
  | solve | apply _root_.two_block_alternating_minimization_state_one <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    two_block_alternating_minimization_block_iterate x1 x2 k 0 = x1 k := by
  first
  | exact _root_.two_block_alternating_minimization_block_iterate_zero
  | exact _root_.two_block_alternating_minimization_block_iterate_zero (x1 := x1) (x2 := x2) (k := k)
  | solve | apply _root_.two_block_alternating_minimization_block_iterate_zero <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    two_block_alternating_minimization_block_iterate x1 x2 k 1 = x2 k := by
  first
  | exact _root_.two_block_alternating_minimization_block_iterate_one
  | exact _root_.two_block_alternating_minimization_block_iterate_one (x1 := x1) (x2 := x2) (k := k)
  | solve | apply _root_.two_block_alternating_minimization_block_iterate_one <;> assumption

#print axioms recovered_6

def recovered_7
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) : E1 × E2 → EReal
  | (x1, x2) => f (x1, x2) + g1 x1 + g2 x2


example : @recovered_7 = @_root_.two_block_alternating_minimization_objective := rfl
#print axioms recovered_7

@[simp] theorem recovered_8
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_objective f g1 g2 (x1, x2) =
      f (x1, x2) + g1 x1 + g2 x2 := by
  first
  | exact _root_.two_block_alternating_minimization_objective_apply
  | exact _root_.two_block_alternating_minimization_objective_apply (f := f) (g1 := g1) (g2 := g2) (x1 := x1) (x2 := x2)
  | solve | apply _root_.two_block_alternating_minimization_objective_apply <;> assumption

#print axioms recovered_8

def recovered_9
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) :
    ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) → EReal :=
  fun x ↦ two_block_alternating_minimization_objective f g1 g2 (x 0, x 1)


example : @recovered_9 = @_root_.two_block_alternating_minimization_objective_blocks := rfl
#print axioms recovered_9

@[simp] theorem recovered_10
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x : (i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) :
    two_block_alternating_minimization_objective_blocks f g1 g2 x =
      f (x 0, x 1) + g1 (x 0) + g2 (x 1) := by
  first
  | exact _root_.two_block_alternating_minimization_objective_blocks_apply
  | exact _root_.two_block_alternating_minimization_objective_blocks_apply (f := f) (g1 := g1) (g2 := g2) (x := x)
  | solve | apply _root_.two_block_alternating_minimization_objective_blocks_apply <;> assumption

#print axioms recovered_10

def recovered_11
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x2 : E2) : E1 → EReal :=
  fun x1 ↦ two_block_alternating_minimization_objective f g1 g2 (x1, x2)

-- Proof sketch: unfold `two_block_alternating_minimization_x1_objective`; evaluation at `x1` is
-- definitionally the displayed one-block objective with `x2` fixed.
/-  Evaluating the `x₁`-subproblem objective gives the expression
`f(x₁, x₂) + g₁(x₁) + g₂(x₂)`. -/

example : @recovered_11 = @_root_.two_block_alternating_minimization_x1_objective := rfl
#print axioms recovered_11

@[simp] theorem recovered_12
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x2 : E2) (x1 : E1) :
    two_block_alternating_minimization_x1_objective f g1 g2 x2 x1 =
      f (x1, x2) + g1 x1 + g2 x2 := by
  first
  | exact _root_.two_block_alternating_minimization_x1_objective_apply
  | exact _root_.two_block_alternating_minimization_x1_objective_apply (f := f) (g1 := g1) (g2 := g2) (x2 := x2) (x1 := x1)
  | solve | apply _root_.two_block_alternating_minimization_x1_objective_apply <;> assumption

#print axioms recovered_12

def recovered_13
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x1 : E1) : E2 → EReal :=
  fun x2 ↦ two_block_alternating_minimization_objective f g1 g2 (x1, x2)

-- Proof sketch: unfold `two_block_alternating_minimization_x2_objective`; evaluation at `x2` is
-- definitionally the displayed one-block objective with `x1` fixed.
/-  Evaluating the `x₂`-subproblem objective gives the expression
`f(x₁, x₂) + g₁(x₁) + g₂(x₂)`. -/

example : @recovered_13 = @_root_.two_block_alternating_minimization_x2_objective := rfl
#print axioms recovered_13

@[simp] theorem recovered_14
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_x2_objective f g1 g2 x1 x2 =
      f (x1, x2) + g1 x1 + g2 x2 := by
  first
  | exact _root_.two_block_alternating_minimization_x2_objective_apply
  | exact _root_.two_block_alternating_minimization_x2_objective_apply (f := f) (g1 := g1) (g2 := g2) (x1 := x1) (x2 := x2)
  | solve | apply _root_.two_block_alternating_minimization_x2_objective_apply <;> assumption

#print axioms recovered_14

@[simp] theorem recovered_15
    (x1k x1Next : E1) (x2k x2Next : E2) (x1 : E1) :
    alternating_minimization_partial_state
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        0
        x1 =
      two_block_alternating_minimization_state x1 x2k := by
  first
  | exact _root_.two_block_partial_state_zero_eq_state
  | exact _root_.two_block_partial_state_zero_eq_state (x1k := x1k) (x1Next := x1Next) (x2k := x2k) (x2Next := x2Next) (x1 := x1)
  | solve | apply _root_.two_block_partial_state_zero_eq_state <;> assumption

#print axioms recovered_15

@[simp] theorem recovered_16
    (x1k x1Next : E1) (x2k x2Next : E2) (x2 : E2) :
    alternating_minimization_partial_state
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        1
        x2 =
      two_block_alternating_minimization_state x1Next x2 := by
  first
  | exact _root_.two_block_partial_state_one_eq_state
  | exact _root_.two_block_partial_state_one_eq_state (x1k := x1k) (x1Next := x1Next) (x2k := x2k) (x2Next := x2Next) (x2 := x2)
  | solve | apply _root_.two_block_partial_state_one_eq_state <;> assumption

#print axioms recovered_16

@[simp] theorem recovered_17
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x1k x1Next : E1) (x2k x2Next : E2) (x1 : E1) :
    alternating_minimization_block_objective
        (two_block_alternating_minimization_objective_blocks f g1 g2)
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        0
        x1 =
      two_block_alternating_minimization_x1_objective f g1 g2 x2k x1 := by
  first
  | exact _root_.two_block_alternating_minimization_block_objective_zero_apply
  | exact _root_.two_block_alternating_minimization_block_objective_zero_apply (f := f) (g1 := g1) (g2 := g2) (x1k := x1k) (x1Next := x1Next) (x2k := x2k) (x2Next := x2Next) (x1 := x1)
  | solve | apply _root_.two_block_alternating_minimization_block_objective_zero_apply <;> assumption

#print axioms recovered_17

@[simp] theorem recovered_18
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x1k x1Next : E1) (x2k x2Next : E2) (x2 : E2) :
    alternating_minimization_block_objective
        (two_block_alternating_minimization_objective_blocks f g1 g2)
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        1
        x2 =
      two_block_alternating_minimization_x2_objective f g1 g2 x1Next x2 := by
  first
  | exact _root_.two_block_alternating_minimization_block_objective_one_apply
  | exact _root_.two_block_alternating_minimization_block_objective_one_apply (f := f) (g1 := g1) (g2 := g2) (x1k := x1k) (x1Next := x1Next) (x2k := x2k) (x2Next := x2Next) (x2 := x2)
  | solve | apply _root_.two_block_alternating_minimization_block_objective_one_apply <;> assumption

#print axioms recovered_18

def recovered_19
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) : E1 × E2 :=
  (x1 (k + 1), x2 k)

-- Proof sketch: unfold `two_block_alternating_minimization_half_step`; the first component of the
-- defining pair is `x1 (k + 1)`.
/-  The first component of the half-step state is the newly updated first block `x₁^{k+1}`. -/

example : @recovered_19 = @_root_.two_block_alternating_minimization_half_step := rfl
#print axioms recovered_19

@[simp] theorem recovered_20
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    (two_block_alternating_minimization_half_step x1 x2 k).1 = x1 (k + 1) := by
  first
  | exact _root_.two_block_alternating_minimization_half_step_fst
  | exact _root_.two_block_alternating_minimization_half_step_fst (x1 := x1) (x2 := x2) (k := k)
  | solve | apply _root_.two_block_alternating_minimization_half_step_fst <;> assumption

#print axioms recovered_20

@[simp] theorem recovered_21
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    (two_block_alternating_minimization_half_step x1 x2 k).2 = x2 k := by
  first
  | exact _root_.two_block_alternating_minimization_half_step_snd
  | exact _root_.two_block_alternating_minimization_half_step_snd (x1 := x1) (x2 := x2) (k := k)
  | solve | apply _root_.two_block_alternating_minimization_half_step_snd <;> assumption

#print axioms recovered_21

theorem recovered_22
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2}
    (h :
      is_alternating_minimization_trajectory
        (two_block_alternating_minimization_objective_blocks f g1 g2)
        (two_block_alternating_minimization_block_iterate x1 x2))
    (k : ℕ) :
    IsMinOn
        (two_block_alternating_minimization_x1_objective f g1 g2 (x2 k))
        Set.univ
        (x1 (k + 1)) ∧
    IsMinOn
        (two_block_alternating_minimization_x2_objective f g1 g2 (x1 (k + 1)))
        Set.univ
        (x2 (k + 1)) := by
  first
  | exact _root_.two_block_alternating_minimization_step
  | exact _root_.two_block_alternating_minimization_step (f := f) (g1 := g1) (g2 := g2) (x1 := x1) (x2 := x2) (h := h) (k := k)
  | solve | apply _root_.two_block_alternating_minimization_step <;> assumption

#print axioms recovered_22

theorem recovered_23
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2}
    (hx0 :
      two_block_alternating_minimization_block_iterate x1 x2 0 ∈
        effective_domain (two_block_alternating_minimization_objective_blocks f g1 g2))
    (hstep :
      ∀ k : ℕ,
        IsMinOn
          (two_block_alternating_minimization_x1_objective f g1 g2 (x2 k))
          Set.univ
          (x1 (k + 1)) ∧
        IsMinOn
          (two_block_alternating_minimization_x2_objective f g1 g2 (x1 (k + 1)))
          Set.univ
          (x2 (k + 1))) :
    is_alternating_minimization_trajectory
      (two_block_alternating_minimization_objective_blocks f g1 g2)
      (two_block_alternating_minimization_block_iterate x1 x2) := by
  first
  | exact _root_.is_alternating_minimization_trajectory_of_two_block_steps
  | exact _root_.is_alternating_minimization_trajectory_of_two_block_steps (f := f) (g1 := g1) (g2 := g2) (x1 := x1) (x2 := x2) (hx0 := hx0) (hstep := hstep)
  | solve | apply _root_.is_alternating_minimization_trajectory_of_two_block_steps <;> assumption

#print axioms recovered_23


instance recovered_25
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2}
    [h : is_two_block_alternating_minimization_trajectory f g1 g2 x1 x2] :
    Fact
      (IsMinOn
        (two_block_alternating_minimization_x2_objective f g1 g2 (x1 0))
        Set.univ
        (x2 0)) where
  out := h.initial

/-  A source-facing two-block trajectory canonically yields the underlying Chapter 14 trajectory. -/

example : @recovered_25 = @_root_.two_block_alternating_minimization_trajectory_initial_fact := rfl
#print axioms recovered_25

theorem recovered_26
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2}
    (hx0 :
      two_block_alternating_minimization_block_iterate x1 x2 0 ∈
        effective_domain (two_block_alternating_minimization_objective_blocks f g1 g2))
    (h : is_two_block_alternating_minimization_trajectory f g1 g2 x1 x2) :
    is_alternating_minimization_trajectory
      (two_block_alternating_minimization_objective_blocks f g1 g2)
      (two_block_alternating_minimization_block_iterate x1 x2) := by
  first
  | exact _root_.is_two_block_alternating_minimization_trajectory_toTrajectory
  | exact _root_.is_two_block_alternating_minimization_trajectory_toTrajectory (f := f) (g1 := g1) (g2 := g2) (x1 := x1) (x2 := x2) (hx0 := hx0) (h := h)
  | solve | apply _root_.is_two_block_alternating_minimization_trajectory_toTrajectory <;> assumption

#print axioms recovered_26

theorem recovered_27
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2}
    (h : is_two_block_alternating_minimization_trajectory f g1 g2 x1 x2)
    (k : ℕ) :
    IsMinOn
        (two_block_alternating_minimization_x1_objective f g1 g2 (x2 k))
        Set.univ
        (x1 (k + 1)) ∧
      IsMinOn
        (two_block_alternating_minimization_x2_objective f g1 g2 (x1 (k + 1)))
        Set.univ
        (x2 (k + 1)) := by
  first
  | exact _root_.is_two_block_alternating_minimization_trajectory_step
  | exact _root_.is_two_block_alternating_minimization_trajectory_step (f := f) (g1 := g1) (g2 := g2) (x1 := x1) (x2 := x2) (h := h) (k := k)
  | solve | apply _root_.is_two_block_alternating_minimization_trajectory_step <;> assumption

#print axioms recovered_27

theorem recovered_28
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2} :
    is_alternating_minimization_trajectory
        (two_block_alternating_minimization_objective_blocks f g1 g2)
        (two_block_alternating_minimization_block_iterate x1 x2) ↔
      two_block_alternating_minimization_block_iterate x1 x2 0 ∈
          effective_domain (two_block_alternating_minimization_objective_blocks f g1 g2) ∧
        ∀ k : ℕ,
          IsMinOn
            (two_block_alternating_minimization_x1_objective f g1 g2 (x2 k))
            Set.univ
            (x1 (k + 1)) ∧
          IsMinOn
            (two_block_alternating_minimization_x2_objective f g1 g2 (x1 (k + 1)))
            Set.univ
            (x2 (k + 1)) := by
  first
  | exact _root_.is_alternating_minimization_trajectory_two_block_iff
  | exact _root_.is_alternating_minimization_trajectory_two_block_iff (f := f) (g1 := g1) (g2 := g2) (x1 := x1) (x2 := x2)
  | solve | apply _root_.is_alternating_minimization_trajectory_two_block_iff <;> assumption

#print axioms recovered_28
end


end


end Recovery_F_6825c7af124a394946e595f8
