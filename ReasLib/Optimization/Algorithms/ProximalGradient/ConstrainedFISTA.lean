/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.FISTA
public import ReasLib.Optimization.Problems.ConstrainedProblem
public import ReasLib.Optimization.Proximal.Point
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
import Mathlib.Tactic.Linarith

/-!
# Projected S-FISTA for constrained Lipschitz minimization

For a convex Lipschitz objective with Lipschitz constant `ℓ_h`, the accuracy parameter
`ε` sets the smoothing parameter `ε / ℓ_h²` and the reciprocal curvature parameter.
Each iteration takes a proximal step at the extrapolated point and then projects onto
the closed convex constraint set, so the current iterate remains feasible.

The module gives FISTA state recursions and the corresponding formulas for the feasible
iterates, extrapolated points, and momentum scalars.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped ProximalPoint

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- The smoothing parameter `μ = ε / ℓ_h²` for constrained projected FISTA. -/
def constrained_s_fista_smoothing_parameter
    (ε ℓh : PosReal) : PosReal :=
  ⟨(ε : ℝ) / (ℓh : ℝ) ^ (2 : ℕ), by
    have hsq : 0 < (ℓh : ℝ) ^ (2 : ℕ) := by
      have hℓh : 0 < (ℓh : ℝ) := PosReal.coe_pos ℓh
      nlinarith
    exact div_pos (PosReal.coe_pos ε) hsq⟩

-- Proof sketch: unfold `constrained_s_fista_smoothing_parameter`; its real value is
-- definitionally `ε / ℓ_h²`.
/-- Coercing the constrained S-FISTA smoothing parameter to `ℝ` recovers the formula
`μ = ε / ℓ_h²`. -/
@[simp] theorem constrained_s_fista_smoothing_parameter_coe
    (ε ℓh : PosReal) :
    ((constrained_s_fista_smoothing_parameter ε ℓh : PosReal) : ℝ) =
      (ε : ℝ) / (ℓh : ℝ) ^ (2 : ℕ) :=
  rfl

/-- The curvature parameter `L̃ = ℓ_h² / ε` for constrained projected FISTA. -/
def constrained_s_fista_curvature_parameter
    (ε ℓh : PosReal) : PosReal :=
  ⟨(ℓh : ℝ) ^ (2 : ℕ) / (ε : ℝ), by
    have hsq : 0 < (ℓh : ℝ) ^ (2 : ℕ) := by
      have hℓh : 0 < (ℓh : ℝ) := PosReal.coe_pos ℓh
      nlinarith
    exact div_pos hsq (PosReal.coe_pos ε)⟩

-- Proof sketch: unfold `constrained_s_fista_curvature_parameter`; its real value is
-- definitionally `ℓ_h² / ε`.
/-- Coercing the constrained S-FISTA curvature parameter to `ℝ` recovers the formula
`L̃ = ℓ_h² / ε`. -/
@[simp] theorem constrained_s_fista_curvature_parameter_coe
    (ε ℓh : PosReal) :
    ((constrained_s_fista_curvature_parameter ε ℓh : PosReal) : ℝ) =
      (ℓh : ℝ) ^ (2 : ℕ) / (ε : ℝ) :=
  rfl

section Problem

variable (h : E → ℝ) (C : Set E) (ℓh : PosReal)
variable [problem : IsConvexLipschitzConstrainedMinimizationProblem h C (PosReal.toNNReal ℓh)]

/-- The projected proximal step `P_C (prox_(μ h) (y))` used in constrained S-FISTA. -/
def constrained_s_fista_next_iterate
    (ε : PosReal) (y : E) : C :=
  let _ : IsProperExtendedRealFunction h.toEReal :=
    problem.objective_toEReal_proper
  let _ : Fact (LowerSemicontinuous h.toEReal) :=
    ⟨problem.objective_toEReal_lowerSemicontinuous⟩
  let _ : Fact (is_convex_function h.toEReal) :=
    ⟨problem.objective_toEReal_convex⟩
  metricProjection C problem.constraint_nonempty problem.constraint_closed
    problem.constraint_convex
    (proxₚ[constrained_s_fista_smoothing_parameter ε ℓh, h.toEReal] y)

/-- For a constrained convex Lipschitz problem `min {h(x) | x ∈ C}`, an
accuracy parameter `ε > 0`, and an initial feasible point `x^0 ∈ C`, the constrained S-FISTA
state sequence is expressed through the chapter's canonical FISTA owner `FISTAState E`,
representing `(x^(k-1), x^k, t_k)`. It starts from `x^(-1) = x^0`, `t_0 = 1`, uses the source
parameters `μ = ε / ℓ_h²` and `L̃ = ℓ_h² / ε`, and recursively applies the projected-proximal
update `x^(k+1) = P_C (prox_(μ h) (y^k))`, where `y^k` is the associated FISTA extrapolated
point. -/
def constrained_s_fista
    (ε : PosReal) (x0 : C) : ℕ → FISTAState E
  | 0 =>
      { xPrev := x0
        xCur := x0
        tCur := 1 }
  | k + 1 =>
      let state := constrained_s_fista ε x0 k
      let xNext := constrained_s_fista_next_iterate h C ℓh ε (fista_extrapolated_point state)
      { xPrev := state.xCur
        xCur := xNext
        tCur := fista_momentum_update state.tCur }

/-- The constrained S-FISTA state sequence starts from
`(x^(-1), x^0, t_0) = (x^0, x^0, 1)`. -/
@[simp] theorem constrained_s_fista_zero
    (ε : PosReal) (x0 : C) :
    constrained_s_fista h C ℓh ε x0 0 =
      { xPrev := x0
        xCur := x0
        tCur := 1 } :=
  rfl

/-- Each constrained S-FISTA successor state is obtained from the previous state by the projected
proximal update and the canonical FISTA momentum update. -/
theorem constrained_s_fista_succ
    (ε : PosReal) (x0 : C) (k : ℕ) :
    constrained_s_fista h C ℓh ε x0 (k + 1) =
      let state := constrained_s_fista h C ℓh ε x0 k
      let xNext := constrained_s_fista_next_iterate h C ℓh ε (fista_extrapolated_point state)
      { xPrev := state.xCur
        xCur := xNext
        tCur := fista_momentum_update state.tCur } :=
  rfl

/-- Every constrained S-FISTA current iterate belongs to the feasible set `C`. -/
theorem constrained_s_fista_mem_constraint
    (ε : PosReal) (x0 : C) (k : ℕ) :
    (constrained_s_fista h C ℓh ε x0 k).xCur ∈ C := by
  induction k with
  | zero =>
      simp [constrained_s_fista]
  | succ k hk =>
      simp [constrained_s_fista]

/-- The feasible constrained S-FISTA iterate sequence `x^k`. -/
def constrained_s_fista_x
    (ε : PosReal) (x0 : C) : ℕ → C :=
  fun k ↦
    ⟨(constrained_s_fista h C ℓh ε x0 k).xCur,
      constrained_s_fista_mem_constraint h C ℓh ε x0 k⟩

/-- The ambient-space constrained S-FISTA iterate sequence `x^k`, obtained by coercing the
feasible iterates into `E` for affine formulas such as the FISTA extrapolation rule. -/
def constrained_s_fista_x_point
    (ε : PosReal) (x0 : C) : ℕ → E :=
  fun k ↦ constrained_s_fista_x h C ℓh ε x0 k

/-- The constrained S-FISTA extrapolated sequence `y^k`. -/
def constrained_s_fista_y
    (ε : PosReal) (x0 : C) : ℕ → E :=
  fun k ↦ fista_extrapolated_point (constrained_s_fista h C ℓh ε x0 k)


/-- The momentum field carried by the constrained S-FISTA state is the canonical FISTA
momentum sequence. -/
theorem constrained_s_fista_tCur_eq
    (ε : PosReal) (x0 : C) (k : ℕ) :
    (constrained_s_fista h C ℓh ε x0 k).tCur = fista_momentum_sequence k := by
  induction k with
  | zero =>
      simp [constrained_s_fista, fista_momentum_sequence]
  | succ k hk =>
      rw [constrained_s_fista, hk, fista_momentum_sequence_succ]

-- Proof sketch: unfold `constrained_s_fista` at `0`; the initial state's feasible iterate is
-- definitionally `x^0`.
/-- The constrained S-FISTA feasible sequence starts at the prescribed initial point `x^0`. -/
@[simp] theorem constrained_s_fista_x_zero
    (ε : PosReal) (x0 : C) :
    constrained_s_fista_x h C ℓh ε x0 0 = x0 := by
  apply Subtype.ext
  simp [constrained_s_fista_x, constrained_s_fista]

-- Proof sketch: unfold `constrained_s_fista` at `0`; the initial state records `y^0 = x^0`.
/-- The constrained S-FISTA extrapolated sequence starts from `y^0 = x^0`. -/
@[simp] theorem constrained_s_fista_y_zero
    (ε : PosReal) (x0 : C) :
    constrained_s_fista_y h C ℓh ε x0 0 =
      constrained_s_fista_x_point h C ℓh ε x0 0 := by
  simp [constrained_s_fista_y, constrained_s_fista_x_point, constrained_s_fista_x,
    constrained_s_fista, fista_extrapolated_point, fista_momentum_update]

-- Proof sketch: unfold `constrained_s_fista` at `k + 1`; the updated state's `xCur` field is
-- definitionally `P_C (prox_(μ h) (y^k))`.
/-- Each constrained S-FISTA successor iterate satisfies
`x^(k+1) = P_C (prox_(μ h) (y^k))`. -/
theorem constrained_s_fista_x_succ
    (ε : PosReal) (x0 : C) (k : ℕ) :
    constrained_s_fista_x h C ℓh ε x0 (k + 1) =
      constrained_s_fista_next_iterate h C ℓh ε
        (constrained_s_fista_y h C ℓh ε x0 k) := by
  apply Subtype.ext
  simp [constrained_s_fista_x, constrained_s_fista, constrained_s_fista_y]

-- Proof sketch: unfold `constrained_s_fista` at `k + 1`; the updated state's `yCur` field is
-- definitionally the FISTA extrapolation formula built from `x^(k+1)`, `x^k`, `t_(k+1)`, and
-- `t_(k+2)`.
/-- The constrained S-FISTA extrapolated sequence satisfies
`y^(k+1) = x^(k+1) + ((t_(k+1) - 1) / t_(k+2)) (x^(k+1) - x^k)`. -/
theorem constrained_s_fista_y_succ
    (ε : PosReal) (x0 : C) (k : ℕ) :
    constrained_s_fista_y h C ℓh ε x0 (k + 1) =
      constrained_s_fista_x_point h C ℓh ε x0 (k + 1) +
        ((fista_momentum_sequence (k + 1) - 1) /
            fista_momentum_sequence (k + 2)) •
          (constrained_s_fista_x_point h C ℓh ε x0 (k + 1) -
            constrained_s_fista_x_point h C ℓh ε x0 k) := by
  rw [constrained_s_fista_y, fista_extrapolated_point_eq]
  have ht :
      (constrained_s_fista h C ℓh ε x0 (k + 1)).tCur =
        fista_momentum_sequence (k + 1) :=
    constrained_s_fista_tCur_eq h C ℓh ε x0 (k + 1)
  have htNext :
      fista_momentum_update ((constrained_s_fista h C ℓh ε x0 (k + 1)).tCur) =
        fista_momentum_sequence (k + 2) := by
    rw [ht, ← fista_momentum_sequence_succ (k + 1)]
  have hxPrev :
      (constrained_s_fista h C ℓh ε x0 (k + 1)).xPrev =
        constrained_s_fista_x_point h C ℓh ε x0 k := by
    rfl
  rw [htNext, ht, hxPrev]
  simp [constrained_s_fista_x_point, constrained_s_fista_x]


include h C ℓh

/-- The internal paired recursion storing both the constrained S-FISTA state
`(x^(k-1), x^k, t_k)` and the textbook extrapolated point `y^k`. -/
def constrained_s_fista_textbook_state_and_y
    (eps : PosReal) (x0 : C) : ℕ → FISTAState E × E
  | 0 =>
      ({ xPrev := x0
         xCur := x0
         tCur := 1 }, x0)
  | k + 1 =>
      let (state, yk) := constrained_s_fista_textbook_state_and_y eps x0 k
      let tNext := fista_momentum_update state.tCur
      let xNext := constrained_s_fista_next_iterate h C ℓh eps yk
      let nextState : FISTAState E :=
        { xPrev := state.xCur
          xCur := xNext
          tCur := tNext }
      let yNext := xNext + ((state.tCur - 1) / tNext) • (xNext - state.xCur)
      (nextState, yNext)

/-- For a constrained convex Lipschitz problem `min { h(x) | x ∈ C }`,
an accuracy parameter `ε > 0`, and an initial feasible point `x^0 ∈ C`, the projected
S-FISTA recursion is the state sequence whose internal companion recursion stores both
the state `(x^(k-1), x^k, t_k)` and the textbook extrapolated point `y^k`. It starts from
`y^0 = x^0`, `t_0 = 1`, uses the source parameters `μ = ε / ℓh^2` and
`L̃ = ℓh^2 / ε`, and evolves by
`x^(k+1) = P_C (prox_(μ h) (y^k))`,
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, and
`y^(k+1) = x^(k+1) + ((t_k - 1) / t_(k+1)) • (x^(k+1) - x^k)`. -/
def constrained_s_fista_textbook
    (eps : PosReal) (x0 : C) : ℕ → FISTAState E :=
  fun k ↦ (constrained_s_fista_textbook_state_and_y h C ℓh eps x0 k).1

/-- Every constrained S-FISTA textbook current iterate belongs to the feasible set `C`. -/
theorem constrained_s_fista_textbook_mem_constraint
    (eps : PosReal) (x0 : C) (k : ℕ) :
    (constrained_s_fista_textbook h C ℓh eps x0 k).xCur ∈ C := by
  -- The paired recursion stores the next feasible point directly in the `xCur` field.
  induction k with
  | zero =>
      simp [constrained_s_fista_textbook, constrained_s_fista_textbook_state_and_y]
  | succ k hk =>
      simp [constrained_s_fista_textbook, constrained_s_fista_textbook_state_and_y]

/-- The feasible iterate sequence `x^k` produced by the projected S-FISTA
recursion. -/
def constrained_s_fista_textbook_x
    (eps : PosReal) (x0 : C) : ℕ → C :=
  fun k ↦
    ⟨(constrained_s_fista_textbook h C ℓh eps x0 k).xCur,
      constrained_s_fista_textbook_mem_constraint h C ℓh eps x0 k⟩

/-- The ambient-space iterate sequence `x^k`, obtained by coercing the feasible iterates into
`E` for affine formulas. -/
def constrained_s_fista_textbook_x_point
    (eps : PosReal) (x0 : C) : ℕ → E :=
  fun k ↦ constrained_s_fista_textbook_x h C ℓh eps x0 k

/-- The projected S-FISTA extrapolated sequence `y^k`. -/
def constrained_s_fista_textbook_y
    (eps : PosReal) (x0 : C) : ℕ → E :=
  fun k ↦ (constrained_s_fista_textbook_state_and_y h C ℓh eps x0 k).2

/-- The momentum field carried by the projected S-FISTA state is the canonical
FISTA momentum sequence. -/
theorem constrained_s_fista_textbook_tCur_eq
    (eps : PosReal) (x0 : C) (k : Nat) :
    (constrained_s_fista_textbook h C ℓh eps x0 k).tCur =
      fista_momentum_sequence k := by
  -- The state projection follows the canonical scalar momentum recursion.
  induction k with
  | zero =>
      simp [constrained_s_fista_textbook, constrained_s_fista_textbook_state_and_y,
        fista_momentum_sequence]
  | succ k hk =>
      -- Freeze the predecessor pair so the successor state's momentum field becomes explicit.
      cases hpair : constrained_s_fista_textbook_state_and_y h C ℓh eps x0 k with
      | mk state yk =>
          have hkState : state.tCur = fista_momentum_sequence k := by
            simpa [constrained_s_fista_textbook, hpair] using hk
          simp [constrained_s_fista_textbook, constrained_s_fista_textbook_state_and_y,
            fista_momentum_sequence_succ, hpair, hkState]

/-- The projected S-FISTA feasible sequence starts at the prescribed initial point
`x^0`. -/
@[simp] theorem constrained_s_fista_textbook_x_zero
    (eps : PosReal) (x0 : C) :
    constrained_s_fista_textbook_x h C ℓh eps x0 0 = x0 := by
  -- Unfolding the initial paired state shows that the feasible iterate is definitionally `x0`.
  apply Subtype.ext
  simp [constrained_s_fista_textbook_x, constrained_s_fista_textbook,
    constrained_s_fista_textbook_state_and_y]

/-- The projected S-FISTA extrapolated sequence starts from `y^0 = x^0`. -/
@[simp] theorem constrained_s_fista_textbook_y_zero
    (eps : PosReal) (x0 : C) :
    constrained_s_fista_textbook_y h C ℓh eps x0 0 =
      constrained_s_fista_textbook_x_point h C ℓh eps x0 0 := by
  -- At time `0`, the paired recursion stores `y^0` as the same point as the initial iterate.
  simp [constrained_s_fista_textbook_y, constrained_s_fista_textbook_x_point,
    constrained_s_fista_textbook_x, constrained_s_fista_textbook,
    constrained_s_fista_textbook_state_and_y]

/-- Each projected S-FISTA successor iterate satisfies
`x^(k+1) = P_C (prox_(μ h) (y^k))`. -/
theorem constrained_s_fista_textbook_x_succ
    (eps : PosReal) (x0 : C) (k : Nat) :
    constrained_s_fista_textbook_x h C ℓh eps x0 (k + 1) =
      constrained_s_fista_next_iterate h C ℓh eps
        (constrained_s_fista_textbook_y h C ℓh eps x0 k) := by
  -- The successor state's `xCur` field is exactly the projected-proximal update of `y^k`.
  apply Subtype.ext
  simp [constrained_s_fista_textbook_x, constrained_s_fista_textbook,
    constrained_s_fista_textbook_y, constrained_s_fista_textbook_state_and_y]

/-- The projected S-FISTA extrapolated sequence satisfies
`y^(k+1) = x^(k+1) + ((t_k - 1) / t_(k+1)) • (x^(k+1) - x^k)`. -/
theorem constrained_s_fista_textbook_y_succ
    (eps : PosReal) (x0 : C) (k : Nat) :
    constrained_s_fista_textbook_y h C ℓh eps x0 (k + 1) =
      constrained_s_fista_textbook_x_point h C ℓh eps x0 (k + 1) +
        ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
          (constrained_s_fista_textbook_x_point h C ℓh eps x0 (k + 1) -
            constrained_s_fista_textbook_x_point h C ℓh eps x0 k) := by
  -- Freeze the predecessor pair so the stored affine update is written in terms of a concrete
  -- predecessor state and extrapolated point.
  cases hpair : constrained_s_fista_textbook_state_and_y h C ℓh eps x0 k with
  | mk state yk =>
      -- Identify the predecessor momentum with the canonical FISTA sequence.
      have ht : state.tCur = fista_momentum_sequence k := by
        simpa [constrained_s_fista_textbook, hpair] using
          (constrained_s_fista_textbook_tCur_eq h C ℓh eps x0 k)
      have htNext :
          fista_momentum_update state.tCur = fista_momentum_sequence (k + 1) := by
        rw [ht, ← fista_momentum_sequence_succ k]
      -- With the predecessor pair fixed, both sides reduce to the same affine formula.
      simp [constrained_s_fista_textbook_y, constrained_s_fista_textbook_state_and_y,
        constrained_s_fista_textbook_x_point, constrained_s_fista_textbook_x,
        constrained_s_fista_textbook, hpair, ht]
      rw [← fista_momentum_update_eq (fista_momentum_sequence k),
        ← fista_momentum_sequence_succ k]

end Problem

end

end
