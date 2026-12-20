/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Scheme
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.MkIffOfInductiveProp
public import ReasLib.Data.Real.Positive

/-!
# Two-block alternating minimization

For an objective given by a coupling plus two block penalties, the first
subproblem fixes the old second block. The resulting half-step fixes the
new first block for the second subproblem. The pair trajectory, with initial
minimization in the second block, is characterized using the general cyclic
scheme on a dependent `Fin 2` product.

The module also defines the partial infima of the full objective and the
marginals obtained by omitting the frozen block's penalty before taking
the infimum over the other block.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

universe w

noncomputable section

section

variable {Ei : Fin 2 → Type w}

/-- The first mixed state of a two-block sweep is the old state with block `0`
replaced by the candidate value. -/
lemma alternating_minimization_partial_state_zero_eq_update
    (xk xNext : (j : Fin 2) → Ei j) (xi : Ei 0) :
    alternating_minimization_partial_state xk xNext 0 xi =
      Function.update xk 0 xi := by
  funext j
  fin_cases j
  · simp [alternating_minimization_partial_state, Function.update]
  · simp [alternating_minimization_partial_state, Function.update]

/-- The second mixed state of a two-block sweep is the exact half-step with block `1`
replaced by the candidate value. -/
lemma alternating_minimization_partial_state_one_eq_update_half
    (xk xNext : (j : Fin 2) → Ei j) (xi : Ei 1) :
    alternating_minimization_partial_state xk xNext 1 xi =
      Function.update (alternating_minimization_partial_state xk xNext 0 (xNext 0)) 1 xi := by
  funext j
  fin_cases j
  · simp [alternating_minimization_partial_state, Function.update]
  · simp [alternating_minimization_partial_state, Function.update]

/-- Replacing block `1` of the exact half-step by the next value in that block
recovers the full next iterate. -/
lemma half_step_update_second_eq_next
    (xk xNext : (j : Fin 2) → Ei j) :
    Function.update (alternating_minimization_partial_state xk xNext 0 (xNext 0)) 1 (xNext 1) =
      xNext := by
  funext j
  fin_cases j
  · simp [alternating_minimization_partial_state, Function.update]
  · simp [Function.update]

end

section

variable {E1 E2 : Type w}

/-- The dependent `Fin 2` block family underlying the two-block product space `E₁ × E₂`. -/
abbrev two_block_alternating_minimization_space
    (E1 E2 : Type w) : Fin 2 → Type w :=
  Fin.cases E1 (fun _ ↦ E2)

/-- The canonical `Fin 2` block-vector view of a pair `(x₁, x₂)`. -/
abbrev two_block_alternating_minimization_state
    (x1 : E1) (x2 : E2) :
    (i : Fin 2) → two_block_alternating_minimization_space E1 E2 i :=
  Fin.cases x1 (fun _ ↦ x2)

/-- The coordinate view of pair iterates as a `Fin 2` alternating-minimization trajectory. -/
def two_block_alternating_minimization_block_iterate
    (x1 : ℕ → E1) (x2 : ℕ → E2) :
    ℕ → (i : Fin 2) → two_block_alternating_minimization_space E1 E2 i :=
  fun k ↦ two_block_alternating_minimization_state (x1 k) (x2 k)

/-- The zeroth coordinate of the two-block state is its first component. -/
@[simp] theorem two_block_alternating_minimization_state_zero
    (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_state x1 x2 0 = x1 :=
  rfl

/-- The first coordinate of the two-block state is its second component. -/
@[simp] theorem two_block_alternating_minimization_state_one
    (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_state x1 x2 1 = x2 :=
  rfl

/-- The zeroth block of the iterate at `k` is `x1 k`. -/
@[simp] theorem two_block_alternating_minimization_block_iterate_zero
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    two_block_alternating_minimization_block_iterate x1 x2 k 0 = x1 k :=
  rfl

/-- The first block of the iterate at `k` is `x2 k`. -/
@[simp] theorem two_block_alternating_minimization_block_iterate_one
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    two_block_alternating_minimization_block_iterate x1 x2 k 1 = x2 k :=
  rfl

/-- The full two-block objective `F(x₁, x₂) = f(x₁, x₂) + g₁(x₁) + g₂(x₂)` on the product
space `E₁ × E₂`. -/
def two_block_alternating_minimization_objective
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) : E1 × E2 → EReal
  | (x1, x2) => f (x1, x2) + g1 x1 + g2 x2

/-- The product objective evaluates to the coupling term plus both coordinate penalties. -/
@[simp] theorem two_block_alternating_minimization_objective_apply
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_objective f g1 g2 (x1, x2) =
      f (x1, x2) + g1 x1 + g2 x2 :=
  rfl

/-- The full two-block objective on the dependent `Fin 2` block-vector view of a product state. -/
def two_block_alternating_minimization_objective_blocks
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) :
    ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) → EReal :=
  fun x ↦ two_block_alternating_minimization_objective f g1 g2 (x 0, x 1)

/-- The block-vector objective evaluates to the coupling term plus both coordinate penalties. -/
@[simp] theorem two_block_alternating_minimization_objective_blocks_apply
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x : (i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) :
    two_block_alternating_minimization_objective_blocks f g1 g2 x =
      f (x 0, x 1) + g1 (x 0) + g2 (x 1) :=
  rfl

/-- The `x₁`-subproblem in two-block alternating minimization with the second block frozen at
`x2`, namely the full one-variable section `x1 ↦ f(x1, x2) + g1(x1) + g2(x2)`. -/
def two_block_alternating_minimization_x1_objective
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x2 : E2) : E1 → EReal :=
  fun x1 ↦ two_block_alternating_minimization_objective f g1 g2 (x1, x2)

-- Proof sketch: unfold `two_block_alternating_minimization_x1_objective`; evaluation at `x1` is
-- definitionally the displayed one-block objective with `x2` fixed.
/-- Evaluating the `x₁`-subproblem objective gives the expression
`f(x₁, x₂) + g₁(x₁) + g₂(x₂)`. -/
@[simp] theorem two_block_alternating_minimization_x1_objective_apply
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x2 : E2) (x1 : E1) :
    two_block_alternating_minimization_x1_objective f g1 g2 x2 x1 =
      f (x1, x2) + g1 x1 + g2 x2 :=
  rfl

/-- The `x₂`-subproblem in two-block alternating minimization with the first block frozen at
`x1`, namely the full one-variable section `x2 ↦ f(x1, x2) + g1(x1) + g2(x2)`. -/
def two_block_alternating_minimization_x2_objective
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x1 : E1) : E2 → EReal :=
  fun x2 ↦ two_block_alternating_minimization_objective f g1 g2 (x1, x2)

-- Proof sketch: unfold `two_block_alternating_minimization_x2_objective`; evaluation at `x2` is
-- definitionally the displayed one-block objective with `x1` fixed.
/-- Evaluating the `x₂`-subproblem objective gives the expression
`f(x₁, x₂) + g₁(x₁) + g₂(x₂)`. -/
@[simp] theorem two_block_alternating_minimization_x2_objective_apply
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal) (x1 : E1) (x2 : E2) :
    two_block_alternating_minimization_x2_objective f g1 g2 x1 x2 =
      f (x1, x2) + g1 x1 + g2 x2 :=
  rfl

/-- The block-`0` mixed state consists of the candidate first block and the old second block. -/
@[simp] theorem two_block_partial_state_zero_eq_state
    (x1k x1Next : E1) (x2k x2Next : E2) (x1 : E1) :
    alternating_minimization_partial_state
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        0
        x1 =
      two_block_alternating_minimization_state x1 x2k := by
  -- Normalize the `Fin 2` mixed state coordinatewise; there is no block before `0`.
  funext j
  fin_cases j
  · exact alternating_minimization_partial_state_apply_self
      (two_block_alternating_minimization_state x1k x2k)
      (two_block_alternating_minimization_state x1Next x2Next) 0 x1
  · change Function.update (two_block_alternating_minimization_state x1k x2k) 0 x1 1 = x2k
    exact Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) x1
      (two_block_alternating_minimization_state x1k x2k)

/-- The block-`1` mixed state consists of the updated first block and the candidate second block. -/
@[simp] theorem two_block_partial_state_one_eq_state
    (x1k x1Next : E1) (x2k x2Next : E2) (x2 : E2) :
    alternating_minimization_partial_state
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        1
        x2 =
      two_block_alternating_minimization_state x1Next x2 := by
  -- Normalize the `Fin 2` mixed state coordinatewise; block `0` comes from `xNext`.
  funext j
  fin_cases j
  · simp [alternating_minimization_partial_state]
  · exact alternating_minimization_partial_state_apply_self
      (two_block_alternating_minimization_state x1k x2k)
      (two_block_alternating_minimization_state x1Next x2Next) 1 x2

/-- The zeroth mixed block objective is the first-coordinate slice with the old second block frozen. -/
@[simp] theorem two_block_alternating_minimization_block_objective_zero_apply
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x1k x1Next : E1) (x2k x2Next : E2) (x1 : E1) :
    alternating_minimization_block_objective
        (two_block_alternating_minimization_objective_blocks f g1 g2)
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        0
        x1 =
      two_block_alternating_minimization_x1_objective f g1 g2 x2k x1 := by
  -- Rewrite the canonical block-`0` objective through the normalized mixed state.
  exact congrArg (two_block_alternating_minimization_objective_blocks f g1 g2)
    (two_block_partial_state_zero_eq_state x1k x1Next x2k x2Next x1)

/-- The first mixed block objective is the second-coordinate slice with the updated first block frozen. -/
@[simp] theorem two_block_alternating_minimization_block_objective_one_apply
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x1k x1Next : E1) (x2k x2Next : E2) (x2 : E2) :
    alternating_minimization_block_objective
        (two_block_alternating_minimization_objective_blocks f g1 g2)
        (two_block_alternating_minimization_state x1k x2k)
        (two_block_alternating_minimization_state x1Next x2Next)
        1
        x2 =
      two_block_alternating_minimization_x2_objective f g1 g2 x1Next x2 := by
  -- Rewrite the canonical block-`1` objective through the normalized mixed state.
  exact congrArg (two_block_alternating_minimization_objective_blocks f g1 g2)
    (two_block_partial_state_one_eq_state x1k x1Next x2k x2Next x2)

/-- The half-step state `x^{k+1/2} = (x1 (k + 1), x2 k)` after the first-block update
and before the second-block update. -/
def two_block_alternating_minimization_half_step
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) : E1 × E2 :=
  (x1 (k + 1), x2 k)

-- Proof sketch: unfold `two_block_alternating_minimization_half_step`; the first component of the
-- defining pair is `x1 (k + 1)`.
/-- The first component of the half-step state is the newly updated first block `x₁^{k+1}`. -/
@[simp] theorem two_block_alternating_minimization_half_step_fst
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    (two_block_alternating_minimization_half_step x1 x2 k).1 = x1 (k + 1) :=
  rfl

-- Proof sketch: unfold `two_block_alternating_minimization_half_step`; the second component of
-- the defining pair is `x2 k`.
/-- The second component of the half-step state is the old second block `x₂^k`. -/
@[simp] theorem two_block_alternating_minimization_half_step_snd
    (x1 : ℕ → E1) (x2 : ℕ → E2) (k : ℕ) :
    (two_block_alternating_minimization_half_step x1 x2 k).2 = x2 k :=
  rfl

/-- At each iteration, an alternating-minimization trajectory on the dependent `Fin 2` view
satisfies the two ordered blockwise minimization clauses on the product space. -/
theorem two_block_alternating_minimization_step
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
  -- Read the two canonical `Fin 2` blockwise minimizing clauses at indices `0` and `1`.
  constructor
  · simpa using! is_alternating_minimization_trajectory_step h k 0
  · simpa using! is_alternating_minimization_trajectory_step h k 1

/-- The two ordered blockwise minimization clauses yield an alternating-minimization trajectory
on the dependent `Fin 2` view when the initial state lies in the effective domain of the objective. -/
theorem is_alternating_minimization_trajectory_of_two_block_steps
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
  refine ⟨hx0, ?_⟩
  intro k i
  rcases hstep k with ⟨hx1, hx2⟩
  -- Split on the two blocks of `Fin 2`; each branch is exactly one two-block step clause.
  fin_cases i
  · simpa using! hx1
  · simpa using! hx2

/-- A two-block Gauss-Seidel trajectory: `x2 0` minimizes the initial second-coordinate slice,
and each iteration updates the first block with the old second block frozen, then the second block
with the updated first block frozen. Initial effective-domain membership is a separate hypothesis
when passing to the general alternating-minimization trajectory. -/
@[mk_iff is_two_block_alternating_minimization_trajectory_iff]
class is_two_block_alternating_minimization_trajectory
    (f : E1 × E2 → EReal) (g1 : E1 → EReal) (g2 : E2 → EReal)
    (x1 : ℕ → E1) (x2 : ℕ → E2) : Prop where
  initial :
    IsMinOn
      (two_block_alternating_minimization_x2_objective f g1 g2 (x1 0))
      Set.univ
      (x2 0)
  step_x1 (k : ℕ) :
    IsMinOn
      (two_block_alternating_minimization_x1_objective f g1 g2 (x2 k))
      Set.univ
      (x1 (k + 1))
  step_x2 (k : ℕ) :
    IsMinOn
      (two_block_alternating_minimization_x2_objective f g1 g2 (x1 (k + 1)))
      Set.univ
      (x2 (k + 1))

/-- A two-block trajectory supplies its initial second-coordinate minimization clause
as a typeclass-searchable fact. -/
instance two_block_alternating_minimization_trajectory_initial_fact
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2}
    [h : is_two_block_alternating_minimization_trajectory f g1 g2 x1 x2] :
    Fact
      (IsMinOn
        (two_block_alternating_minimization_x2_objective f g1 g2 (x1 0))
        Set.univ
        (x2 0)) where
  out := h.initial

/-- A two-block trajectory yields a general alternating-minimization trajectory on its dependent
`Fin 2` view, provided the initial state belongs to the effective domain of the full objective. -/
theorem is_two_block_alternating_minimization_trajectory_toTrajectory
    {f : E1 × E2 → EReal} {g1 : E1 → EReal} {g2 : E2 → EReal}
    {x1 : ℕ → E1} {x2 : ℕ → E2}
    (hx0 :
      two_block_alternating_minimization_block_iterate x1 x2 0 ∈
        effective_domain (two_block_alternating_minimization_objective_blocks f g1 g2))
    (h : is_two_block_alternating_minimization_trajectory f g1 g2 x1 x2) :
    is_alternating_minimization_trajectory
      (two_block_alternating_minimization_objective_blocks f g1 g2)
      (two_block_alternating_minimization_block_iterate x1 x2) :=
  is_alternating_minimization_trajectory_of_two_block_steps
    hx0
    (fun k ↦ ⟨h.step_x1 k, h.step_x2 k⟩)

/-- Each outer iteration of a two-block trajectory satisfies both ordered minimization clauses. -/
theorem is_two_block_alternating_minimization_trajectory_step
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
        (x2 (k + 1)) :=
  ⟨h.step_x1 k, h.step_x2 k⟩

/-- The general alternating-minimization trajectory on the dependent `Fin 2` view is equivalent
to initial effective-domain membership and the two ordered block minimization clauses.
The separate initial second-coordinate minimization is recorded by
`is_two_block_alternating_minimization_trajectory`. -/
theorem is_alternating_minimization_trajectory_two_block_iff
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
  constructor
  · intro h
    exact ⟨is_alternating_minimization_trajectory_zero h,
      two_block_alternating_minimization_step h⟩
  · rintro ⟨hx0, hstep⟩
    exact is_alternating_minimization_trajectory_of_two_block_steps hx0 hstep


section

variable [NormedAddCommGroup E1] [NormedSpace ℝ E1]
variable [NormedAddCommGroup E2] [NormedSpace ℝ E2]

/-- The smooth term on a dependent two-block vector obtained by evaluating a pair function at its two coordinates. -/
abbrev twoBlockAlternatingMinimizationSmoothTerm
    (f : E1 × E2 → ℝ) :
    ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) → ℝ :=
  fun x ↦ f (x 0, x 1)

/-- The dependent two-block penalty family formed from the penalties on the first and second coordinates. -/
abbrev twoBlockAlternatingMinimizationPenalties
    (g1 : E1 → EReal) (g2 : E2 → EReal) :
    ∀ i : Fin 2, two_block_alternating_minimization_space E1 E2 i → EReal :=
  Fin.cases g1 fun _ ↦ g2

/-- The canonical `Fin 2` optimal-set view of a pair-valued optimal set. -/
abbrev twoBlockAlternatingMinimizationOptimalSet
    (XStar : Set (E1 × E2)) :
    Set ((i : Fin 2) → two_block_alternating_minimization_space E1 E2 i) :=
  {x | (x 0, x 1) ∈ XStar}

/-- The conservative global smoothness modulus given by the maximum of two positive coordinate moduli. -/
abbrev twoBlockAlternatingMinimizationGlobalSmoothness
    (L1 L2 : PosReal) : NNReal :=
  max (PosReal.toNNReal L1) (PosReal.toNNReal L2)

/-- The infimum of the two-block objective over the second coordinate with the first coordinate fixed. -/
noncomputable abbrev twoBlockX1PartialInfimum
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) :
    E1 → EReal :=
  fun y1 ↦
    sInf <| Set.range fun z2 : E2 ↦
      two_block_alternating_minimization_objective f.toEReal g1 g2 (y1, z2)

/-- The infimum of the two-block objective over the first coordinate with the second coordinate fixed. -/
noncomputable abbrev twoBlockX2PartialInfimum
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) :
    E2 → EReal :=
  fun y2 ↦
    sInf <| Set.range fun z1 : E1 ↦
      two_block_alternating_minimization_objective f.toEReal g1 g2 (z1, y2)

/-- The infimum over the second coordinate of the smooth term plus its penalty, with the first coordinate fixed. -/
noncomputable abbrev twoBlockX1InactiveMarginal
    (f : E1 × E2 → ℝ) (g2 : E2 → EReal) :
    E1 → EReal :=
  fun y1 ↦
    sInf <| Set.range fun z2 : E2 ↦ (((f (y1, z2) : ℝ) : EReal)) + g2 z2

/-- The infimum over the first coordinate of the smooth term plus its penalty, with the second coordinate fixed. -/
noncomputable abbrev twoBlockX2InactiveMarginal
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) :
    E2 → EReal :=
  fun y2 ↦
    sInf <| Set.range fun z1 : E1 ↦ (((f (z1, y2) : ℝ) : EReal)) + g1 z1

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- At a fixed first coordinate, the first partial infimum is the infimum of the full
objective over the second coordinate. -/
@[simp] theorem twoBlockX1PartialInfimum_apply
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) (y1 : E1) :
    twoBlockX1PartialInfimum f g1 g2 y1 =
      sInf (Set.range fun z2 : E2 ↦
        two_block_alternating_minimization_objective f.toEReal g1 g2 (y1, z2)) :=
  rfl

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- At a fixed second coordinate, the second partial infimum is the infimum of the full
objective over the first coordinate. -/
@[simp] theorem twoBlockX2PartialInfimum_apply
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (g2 : E2 → EReal) (y2 : E2) :
    twoBlockX2PartialInfimum f g1 g2 y2 =
      sInf (Set.range fun z1 : E1 ↦
        two_block_alternating_minimization_objective f.toEReal g1 g2 (z1, y2)) :=
  rfl

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- At a fixed first coordinate, the inactive marginal takes the infimum of the smooth
term plus the second penalty over the second coordinate. -/
@[simp] theorem twoBlockX1InactiveMarginal_apply
    (f : E1 × E2 → ℝ) (g2 : E2 → EReal) (y1 : E1) :
    twoBlockX1InactiveMarginal f g2 y1 =
      sInf (Set.range fun z2 : E2 ↦ (((f (y1, z2) : ℝ) : EReal)) + g2 z2) :=
  rfl

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- At a fixed second coordinate, the inactive marginal takes the infimum of the smooth
term plus the first penalty over the first coordinate. -/
@[simp] theorem twoBlockX2InactiveMarginal_apply
    (f : E1 × E2 → ℝ) (g1 : E1 → EReal) (y2 : E2) :
    twoBlockX2InactiveMarginal f g1 y2 =
      sInf (Set.range fun z1 : E1 ↦ (((f (z1, y2) : ℝ) : EReal)) + g1 z1) :=
  rfl

/-- Each coordinate of the two-block family inherits its normed additive group structure. -/
instance twoBlockAlternatingMinimizationSpaceNormedAddCommGroup :
    (i : Fin 2) → NormedAddCommGroup (two_block_alternating_minimization_space E1 E2 i)
  | 0 => by
      simpa [two_block_alternating_minimization_space] using
        (inferInstance : NormedAddCommGroup E1)
  | 1 => by
      simpa [two_block_alternating_minimization_space] using!
        (inferInstance : NormedAddCommGroup E2)

/-- Each coordinate of the two-block family inherits its real normed space structure. -/
instance twoBlockAlternatingMinimizationSpaceNormedSpace :
    (i : Fin 2) → NormedSpace ℝ (two_block_alternating_minimization_space E1 E2 i)
  | 0 => by
      simpa [two_block_alternating_minimization_space] using!
        (inferInstance : NormedSpace ℝ E1)
  | 1 => by
      simpa [two_block_alternating_minimization_space] using!
        (inferInstance : NormedSpace ℝ E2)


end

end
