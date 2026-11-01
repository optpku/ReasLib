module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Data.EReal.Basic

@[expose] public section

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}

/-- The mixed block state used in the `i`-th alternating-minimization subproblem: blocks strictly
before `i` come from the next outer iterate `xNext`, the `i`-th block is the candidate value
`xi`, and blocks from `i + 1` onward remain those of the current iterate `xk`. -/
def alternating_minimization_partial_state
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) : (j : Fin p) → Ei j :=
  fun j ↦ if j.1 < i.1 then xNext j else Function.update xk i xi j

/-- At the active block, `alternating_minimization_partial_state xk xNext i xi` takes the candidate
value `xi`. -/
@[simp] theorem alternating_minimization_partial_state_apply_self
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xNext i xi i = xi := by
  simp [alternating_minimization_partial_state]

/-- In the fixed-base case `xNext = xk`, the mixed state is exactly the block update
`Function.update xk i xi`. -/
@[simp] theorem alternating_minimization_partial_state_base
    (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xk i xi = Function.update xk i xi := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [alternating_minimization_partial_state]
  · simp [alternating_minimization_partial_state, hji]

/-- The `i`-th block objective of alternating minimization obtained by freezing the earlier blocks
at their updated values from `xNext` and the later blocks at their old values from `xk`. -/
def alternating_minimization_block_objective
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) : Ei i → EReal :=
  fun xi ↦ F (alternating_minimization_partial_state xk xNext i xi)

/-- Evaluating the `i`-th alternating-minimization block objective at `xi` applies `F` to the
corresponding mixed block state. -/
@[simp] theorem alternating_minimization_block_objective_apply
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xNext i xi =
      F (alternating_minimization_partial_state xk xNext i xi) := by
  rfl

/-- In the fixed-base case `xNext = xk`, the one-block objective evaluates by updating
only the active block `i`. -/
@[simp] theorem alternating_minimization_block_objective_base_apply
    (F : ((i : Fin p) → Ei i) → EReal) (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xk i xi = F (Function.update xk i xi) := by
  rw [alternating_minimization_block_objective_apply, alternating_minimization_partial_state_base]

/-- A sequence follows cyclic alternating minimization when it starts in the effective domain
and each next block value globally minimizes the objective with earlier blocks taken from the
next iterate and later blocks taken from the current iterate. -/
class is_alternating_minimization_trajectory
    (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i) : Prop where
  /-- The initial iterate lies in the effective domain of the objective. -/
  zero_mem_effective_domain : x 0 ∈ effective_domain F
  /-- Each next block value globally minimizes its mixed block objective. -/
  step_isMinOn (k : ℕ) (i : Fin p) :
    IsMinOn
      (alternating_minimization_block_objective F (x k) (x (k + 1)) i)
      Set.univ
      (x (k + 1) i)

/-- An alternating-minimization trajectory canonically yields the effective-domain fact for its
initial iterate. -/
instance alternating_minimization_trajectory_zero_fact
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    [h : is_alternating_minimization_trajectory F x] :
    Fact (x 0 ∈ effective_domain F) where
  out := h.zero_mem_effective_domain

/-- An alternating-minimization trajectory starts from a point of `dom(F)`. -/
@[simp] theorem is_alternating_minimization_trajectory_zero
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) :
    x 0 ∈ effective_domain F := by
  exact h.zero_mem_effective_domain

/-- At each outer iteration and each block, an alternating-minimization trajectory chooses the
next block value from the argmin set of the corresponding mixed block objective. -/
theorem is_alternating_minimization_trajectory_step
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) (k : ℕ) (i : Fin p) :
    IsMinOn
      (alternating_minimization_block_objective F (x k) (x (k + 1)) i)
      Set.univ
      (x (k + 1) i) := by
  exact h.step_isMinOn k i

end
