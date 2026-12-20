/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.FourPiecePeriodic
public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation.BreakpointChecks
public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation.Scalar
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Minimal validity of the four-piece group function

The unshifted four-piece coefficient has matching affine branches at the
interior breakpoints and glues continuously across integer endpoints.
For `0 < t` and `1 / 2 + t ≤ f < 1`, it is nonnegative and satisfies the
group symmetry identity. A finite check at locally convex breakpoints
proves subadditivity, yielding minimal validity for the scalar pure
integer infinite relaxation.

The module also computes a central additivity rectangle and characterizes
when its coordinate and sum projections cover the central cell.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 6.
-/

@[expose] public section

namespace FourPiecePeriodic

/-- The left interior breakpoint of the unshifted four-piece function. -/
noncomputable abbrev _root_.pi2LeftBreakpoint (_t f : ℝ) : ℝ :=
  1 - f

/-- The middle-left breakpoint of the unshifted four-piece function. -/
noncomputable abbrev _root_.pi2MiddleLeftBreakpoint (t f : ℝ) : ℝ :=
  1 - f + t / (2 - f + t)

/-- The middle-right breakpoint of the unshifted four-piece function. -/
noncomputable abbrev _root_.pi2MiddleRightBreakpoint (t f : ℝ) : ℝ :=
  1 - t / (2 - f + t)

/-- For `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, the denominators `1 - f`, `2 - f`, and `2 - f + t`
are positive, and `0 < f` and `t < f`. -/
private theorem unshifted_parameterFacts
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    0 < f ∧ t < f ∧ 0 < 1 - f ∧ 0 < 2 - f ∧ 0 < 2 - f + t := by
  -- First isolate the scalar inequalities that recur throughout the four-cell geometry.
  have hf_pos : 0 < f := by
    linarith
  have htf : t < f := by
    linarith
  constructor
  · exact hf_pos
  constructor
  · exact htf
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- If `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, the three interior breakpoints of the unshifted
four-piece function are strictly ordered in `(0, 1)`. -/
theorem unshifted_breakpointOrder
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    0 < pi2LeftBreakpoint t f ∧
      pi2LeftBreakpoint t f < pi2MiddleLeftBreakpoint t f ∧
        pi2MiddleLeftBreakpoint t f < pi2MiddleRightBreakpoint t f ∧
          pi2MiddleRightBreakpoint t f < 1 := by
  rcases unshifted_parameterFacts ht hft hf with ⟨_, htf, h1f, h2f, hden⟩
  have hleft_lt_mid :
      pi2LeftBreakpoint t f < pi2MiddleLeftBreakpoint t f := by
    -- The second breakpoint is obtained by shifting the first by a positive fraction.
    dsimp [pi2LeftBreakpoint, pi2MiddleLeftBreakpoint]
    have hfrac : 0 < t / (2 - f + t) := by
      exact div_pos ht hden
    linarith
  have hmid_lt_right :
      pi2MiddleLeftBreakpoint t f < pi2MiddleRightBreakpoint t f := by
    -- The middle gap simplifies to a positive rational expression in `f - t` and `2 - f`.
    have hnum : 0 < (2 - f) * (f - t) := by
      positivity
    have hgap :
        pi2MiddleRightBreakpoint t f - pi2MiddleLeftBreakpoint t f =
          ((2 - f) * (f - t)) / (2 - f + t) := by
      dsimp [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]
      field_simp [hden.ne']
      ring
    have hgap_pos :
        0 < pi2MiddleRightBreakpoint t f - pi2MiddleLeftBreakpoint t f := by
      rw [hgap]
      exact div_pos hnum hden
    linarith
  have hright_lt_one : pi2MiddleRightBreakpoint t f < 1 := by
    -- The last breakpoint lies one positive fraction below `1`.
    dsimp [pi2MiddleRightBreakpoint]
    have hfrac : 0 < t / (2 - f + t) := by
      exact div_pos ht hden
    linarith
  constructor
  · simpa [pi2LeftBreakpoint] using h1f
  constructor
  · exact hleft_lt_mid
  constructor
  · exact hmid_lt_right
  · exact hright_lt_one

/-- The adjacent affine formulas for the unshifted four-piece function match at the left interior
breakpoint. -/
private theorem unshifted_leftBranchMatch
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    pi2LeftBreakpoint t f / (1 - f) =
      (1 - pi2LeftBreakpoint t f + t - f) / t := by
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, h1f, _, _⟩
  -- Both adjacent formulas evaluate to `1` at `1 - f`.
  dsimp [pi2LeftBreakpoint]
  field_simp [ht.ne', sub_ne_zero.mpr hf.ne]
  ring

/-- The adjacent affine formulas for the unshifted four-piece function match at the middle-left
breakpoint. -/
private theorem unshifted_middleLeftBranchMatch
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    (1 - pi2MiddleLeftBreakpoint t f + t - f) / t =
      pi2MiddleLeftBreakpoint t f / (2 - f) := by
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, _, h2f, hden⟩
  -- The source formulas were designed so the descending and central affine pieces glue exactly.
  dsimp [pi2MiddleLeftBreakpoint]
  field_simp [ht.ne', h2f.ne', hden.ne']
  ring

/-- The adjacent affine formulas for the unshifted four-piece function match at the middle-right
breakpoint. -/
private theorem unshifted_middleRightBranchMatch
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    pi2MiddleRightBreakpoint t f / (2 - f) =
      (1 - pi2MiddleRightBreakpoint t f) / t := by
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, _, h2f, hden⟩
  -- The central and right affine pieces also meet without a jump.
  dsimp [pi2MiddleRightBreakpoint]
  field_simp [ht.ne', h2f.ne', hden.ne']
  ring

/-- On the left cell, the unshifted four-piece function is given by the slope `1 / (1 - f)`. -/
theorem _root_.example_6_23_pi2_eq_on_leftCell
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu : u ∈ Set.Icc (0 : ℝ) (pi2LeftBreakpoint t f)) :
    example_6_23_pi2 t f u = u / (1 - f) := by
  -- On `[0, 1 - f]`, the first branch of the source formula is active.
  have hu_upper : u ≤ 1 - f := by
    simpa [pi2LeftBreakpoint] using hu.2
  have hu1 : u < 1 := by
    linarith
  have hformula := example_6_23_pi2_eq_on_Ico t f u hu.1 hu1
  simpa [hu_upper] using hformula

/-- On the descending cell, the unshifted four-piece function is given by the slope `-1 / t`. -/
private theorem unshifted_eq_on_descendingCell
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu : u ∈ Set.Ioc (pi2LeftBreakpoint t f) (pi2MiddleLeftBreakpoint t f)) :
    example_6_23_pi2 t f u = (1 - u + t - f) / t := by
  -- Between the first two breakpoints, the second branch is the unique active one.
  have hu0 : 0 ≤ u := by
    rcases unshifted_breakpointOrder ht hft hf with ⟨hleft_pos, _, _, _⟩
    exact le_of_lt (lt_trans hleft_pos hu.1)
  have hu1 : u < 1 := by
    rcases unshifted_breakpointOrder ht hft hf with ⟨_, _, hmid_lt_right, hright_lt_one⟩
    have hu_upper : u ≤ pi2MiddleLeftBreakpoint t f := hu.2
    exact lt_of_le_of_lt hu_upper (lt_trans hmid_lt_right hright_lt_one)
  have hformula := example_6_23_pi2_eq_on_Ico t f u hu0 hu1
  have hnot_left : ¬ u ≤ 1 - f := by
    simpa [pi2LeftBreakpoint] using not_le.mpr hu.1
  have hu_mid : u ≤ 1 - f + t / (2 - f + t) := by
    simpa [pi2MiddleLeftBreakpoint] using hu.2
  simpa [hnot_left, hu_mid] using hformula

/-- On the central cell, the unshifted four-piece function is given by the slope `1 / (2 - f)`. -/
private theorem unshifted_eq_on_centralCell
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu : u ∈ Set.Ioc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f)) :
    example_6_23_pi2 t f u = u / (2 - f) := by
  -- Past the descending cell and before the last breakpoint, the third branch is active.
  have hu0 : 0 ≤ u := by
    rcases unshifted_breakpointOrder ht hft hf with ⟨hleft_pos, hleft_lt_mid, _, _⟩
    exact le_of_lt (lt_trans (lt_trans hleft_pos hleft_lt_mid) hu.1)
  have hu1 : u < 1 := by
    rcases unshifted_breakpointOrder ht hft hf with ⟨_, _, _, hright_lt_one⟩
    exact lt_of_le_of_lt hu.2 hright_lt_one
  have hformula := example_6_23_pi2_eq_on_Ico t f u hu0 hu1
  have hnot_left : ¬ u ≤ 1 - f := by
    have : pi2LeftBreakpoint t f < u := by
      rcases unshifted_breakpointOrder ht hft hf with ⟨_, hleft_lt_mid, _, _⟩
      exact lt_trans hleft_lt_mid hu.1
    simpa [pi2LeftBreakpoint] using not_le.mpr this
  have hnot_mid : ¬ u ≤ 1 - f + t / (2 - f + t) := by
    simpa [pi2MiddleLeftBreakpoint] using not_le.mpr hu.1
  have hu_right : u ≤ 1 - t / (2 - f + t) := by
    simpa [pi2MiddleRightBreakpoint] using hu.2
  simpa [hnot_left, hnot_mid, hu_right] using hformula

/-- On the right open cell, the unshifted four-piece function is given by the slope `-1 / t`. -/
private theorem unshifted_eq_on_rightOpenCell
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu : u ∈ Set.Ioo (pi2MiddleRightBreakpoint t f) 1) :
    example_6_23_pi2 t f u = (1 - u) / t := by
  -- Strictly past the last breakpoint and still below `1`, only the final branch remains.
  have hu0 : 0 ≤ u := by
    rcases unshifted_breakpointOrder ht hft hf with ⟨hleft_pos, hleft_lt_mid, hmid_lt_right, _⟩
    exact le_of_lt (lt_trans (lt_trans (lt_trans hleft_pos hleft_lt_mid) hmid_lt_right) hu.1)
  have hformula := example_6_23_pi2_eq_on_Ico t f u hu0 hu.2
  have hnot_left : ¬ u ≤ 1 - f := by
    have : pi2LeftBreakpoint t f < u := by
      rcases unshifted_breakpointOrder ht hft hf with ⟨_, hleft_lt_mid, hmid_lt_right, _⟩
      exact lt_trans (lt_trans hleft_lt_mid hmid_lt_right) hu.1
    simpa [pi2LeftBreakpoint] using not_le.mpr this
  have hnot_mid : ¬ u ≤ 1 - f + t / (2 - f + t) := by
    have : pi2MiddleLeftBreakpoint t f < u := by
      rcases unshifted_breakpointOrder ht hft hf with ⟨_, _, hmid_lt_right, _⟩
      exact lt_trans hmid_lt_right hu.1
    simpa [pi2MiddleLeftBreakpoint] using not_le.mpr this
  have hnot_right : ¬ u ≤ 1 - t / (2 - f + t) := by
    simpa [pi2MiddleRightBreakpoint] using not_le.mpr hu.1
  simpa [hnot_left, hnot_mid, hnot_right] using hformula

/-- In the weak parameter range, the unshifted four-piece function is zero at `0` and `1` and
equals one at its first breakpoint. -/
theorem unshifted_keyValues
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    example_6_23_pi2 t f 0 = 0 ∧
      example_6_23_pi2 t f (pi2LeftBreakpoint t f) = 1 ∧
        example_6_23_pi2 t f 1 = 0 := by
  -- These are the three endpoint values that the later minimality and rigidity proof will reuse.
  have hzero :
      example_6_23_pi2 t f 0 = 0 := by
    simpa using
      example_6_23_pi2_eq_on_leftCell ht hft hf
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (pi2LeftBreakpoint t f) by
          rcases unshifted_breakpointOrder ht hft hf with ⟨hleft_pos, _, _, _⟩
          exact ⟨le_rfl, hleft_pos.le⟩)
  have hleft :
      example_6_23_pi2 t f (pi2LeftBreakpoint t f) = 1 := by
    have hval :=
      example_6_23_pi2_eq_on_leftCell ht hft hf
        (show pi2LeftBreakpoint t f ∈ Set.Icc (0 : ℝ) (pi2LeftBreakpoint t f) by
          rcases unshifted_breakpointOrder ht hft hf with ⟨hleft_pos, _, _, _⟩
          exact ⟨hleft_pos.le, le_rfl⟩)
    dsimp [pi2LeftBreakpoint] at hval ⊢
    rcases unshifted_parameterFacts ht hft hf with ⟨_, _, h1f, _, _⟩
    field_simp [sub_ne_zero.mpr hf.ne] at hval
    linarith
  have hone :
      example_6_23_pi2 t f 1 = 0 := by
    have hperiodic := example_6_23_pi2_periodic t f
    calc
      example_6_23_pi2 t f 1 = example_6_23_pi2 t f 0 := by simpa using hperiodic 0
      _ = 0 := hzero
  exact ⟨hzero, hleft, hone⟩

/-- The middle-left breakpoint lies on the common value of the descending and central affine
branches. -/
private theorem unshifted_value_at_middleLeft
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    example_6_23_pi2 t f (pi2MiddleLeftBreakpoint t f) =
      pi2MiddleLeftBreakpoint t f / (2 - f) := by
  -- Evaluate `π₂` at the right endpoint of the descending cell and rewrite through the branch
  -- match identity.
  let α : ℝ := pi2LeftBreakpoint t f
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  have hβ_formula :
      example_6_23_pi2 t f β = (1 - β + t - f) / t := by
    simpa [α, β] using
      unshifted_eq_on_descendingCell ht hft hf
        (show β ∈ Set.Ioc α β by
          rcases unshifted_breakpointOrder ht hft hf with ⟨_, hαβ, _, _⟩
          exact ⟨hαβ, le_rfl⟩)
  calc
    example_6_23_pi2 t f (pi2MiddleLeftBreakpoint t f)
        = (1 - β + t - f) / t := by simpa [β] using hβ_formula
    _ = pi2MiddleLeftBreakpoint t f / (2 - f) := by
      simpa [β] using unshifted_middleLeftBranchMatch ht hft hf

/-- The middle-right breakpoint lies on the common value of the central and right affine branches. -/
private theorem unshifted_value_at_middleRight
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    example_6_23_pi2 t f (pi2MiddleRightBreakpoint t f) =
      pi2MiddleRightBreakpoint t f / (2 - f) := by
  -- The central-cell formula already includes the right endpoint of that cell.
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  simpa [β, γ] using
    unshifted_eq_on_centralCell ht hft hf
      (show γ ∈ Set.Ioc β γ by
        rcases unshifted_breakpointOrder ht hft hf with ⟨_, _, hβγ, _⟩
        exact ⟨hβγ, le_rfl⟩)

/-- If `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, twice the middle-left breakpoint lies at or below
the middle-right breakpoint, giving a central self-additivity window. -/
theorem unshifted_two_mul_middleLeft_le_middleRight
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    2 * pi2MiddleLeftBreakpoint t f ≤ pi2MiddleRightBreakpoint t f := by
  -- Clearing the common denominator reduces the breakpoint comparison to the source hypothesis.
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, _, _, hden⟩
  dsimp [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]
  field_simp [hden.ne']
  nlinarith

/-- The two middle breakpoints of the unshifted four-piece function add up to the central width `2
- f`. -/
theorem unshifted_middleBreakpoints_sum
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    pi2MiddleLeftBreakpoint t f + pi2MiddleRightBreakpoint t f = 2 - f := by
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, _, _, hden⟩
  -- Expanding the two breakpoint definitions makes the shared denominator cancel immediately.
  dsimp [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]
  field_simp [hden.ne']
  ring

/-- On the closed central cell, the unshifted four-piece function is exactly the affine branch `u
↦ u / (2 - f)`. -/
theorem _root_.example_6_23_pi2_eq_on_closedCentralCell
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu : u ∈ Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f)) :
    example_6_23_pi2 t f u = u / (2 - f) := by
  -- At the left endpoint use the previously computed glued value; every other point lies in the
  -- half-open central cell handled by the branch formula.
  by_cases hu_left : u = pi2MiddleLeftBreakpoint t f
  · subst u
    exact unshifted_value_at_middleLeft ht hft hf
  · exact unshifted_eq_on_centralCell ht hft hf
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hu_left), hu.2⟩

/-- The periodic extension of the unshifted four-piece function reduces every input to its
fractional part. -/
theorem unshifted_eq_fract
    (t f r : ℝ) :
    example_6_23_pi2 t f r = example_6_23_pi2 t f (Int.fract r) := by
  -- Rewrite the input as an integer translate of its fractional part and remove that translate by
  -- periodicity.
  have hr : r = (Int.floor r : ℝ) + Int.fract r := by
    simpa [add_comm] using (Int.fract_add_floor r).symm
  rw [hr]
  simpa [one_mul, add_comm, add_left_comm, add_assoc] using
    (example_6_23_pi2_periodic t f).int_mul (Int.floor r) (Int.fract r)

/-- On the fundamental interval `[0, 1)`, the symmetry equation for the unshifted four-piece
function holds. -/
private theorem unshifted_symmetryOnIco
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u) = 1 := by
  let α : ℝ := pi2LeftBreakpoint t f
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  rcases unshifted_breakpointOrder ht hft hf with ⟨hα_pos, hαβ, hβγ, hγ_lt_one⟩
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, h1f, h2f, hden⟩
  by_cases hu_left : u ≤ α
  · -- On the left cell, the companion point is `α - u`, which remains on the same cell.
    have hu_formula :
        example_6_23_pi2 t f u = u / (1 - f) := by
      simpa [α] using
        example_6_23_pi2_eq_on_leftCell ht hft hf
          (show u ∈ Set.Icc (0 : ℝ) α by simpa [α] using ⟨hu0, hu_left⟩)
    have hshift :
        example_6_23_pi2 t f (-f - u) = example_6_23_pi2 t f (α - u) := by
      have hper := example_6_23_pi2_periodic t f (-f - u)
      simpa [α, pi2LeftBreakpoint, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        hper.symm
    have hcomp_mem : α - u ∈ Set.Icc (0 : ℝ) α := by
      constructor <;> linarith
    have hcomp_formula :
        example_6_23_pi2 t f (α - u) = (α - u) / (1 - f) := by
      simpa [α] using example_6_23_pi2_eq_on_leftCell ht hft hf hcomp_mem
    calc
      example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u)
          = u / (1 - f) + (α - u) / (1 - f) := by
              rw [hu_formula, hshift, hcomp_formula]
      _ = 1 := by
        dsimp [α, pi2LeftBreakpoint]
        field_simp [sub_ne_zero.mpr hf.ne]
        ring
  · have hu_left' : α < u := lt_of_not_ge hu_left
    by_cases hu_desc : u ≤ β
    · -- On the descending cell, the companion point is `2 - f - u`, which lands on the final
      -- right branch or its shared breakpoint with the central cell.
      have hu_formula :
          example_6_23_pi2 t f u = (1 - u + t - f) / t := by
        simpa [α, β] using
          unshifted_eq_on_descendingCell ht hft hf
            (show u ∈ Set.Ioc α β by simpa [α, β] using ⟨hu_left', hu_desc⟩)
      have hshift₁ :
          example_6_23_pi2 t f (-f - u) = example_6_23_pi2 t f (α - u) := by
        have hper := example_6_23_pi2_periodic t f (-f - u)
        simpa [α, pi2LeftBreakpoint, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          hper.symm
      have hshift₂ :
          example_6_23_pi2 t f (α - u) = example_6_23_pi2 t f (1 + α - u) := by
        have hper := example_6_23_pi2_periodic t f (α - u)
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hper.symm
      by_cases hu_atβ : u = β
      · have hcomp_eq : 1 + α - u = γ := by
          rw [hu_atβ]
          dsimp [α, β, γ, pi2LeftBreakpoint, pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]
          field_simp [hden.ne']
          ring
        have hcomp_formula :
            example_6_23_pi2 t f (1 + α - u) = (1 + α - u) / (2 - f) := by
          rw [hcomp_eq]
          simpa [β, γ] using
            unshifted_eq_on_centralCell ht hft hf
              (show γ ∈ Set.Ioc β γ by exact ⟨hβγ, le_rfl⟩)
        calc
          example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u)
              = (1 - u + t - f) / t + (1 + α - u) / (2 - f) := by
                  rw [hu_formula, hshift₁, hshift₂, hcomp_formula]
          _ = 1 := by
            rw [hu_atβ]
            dsimp [α, β, pi2LeftBreakpoint, pi2MiddleLeftBreakpoint]
            field_simp [ht.ne', h2f.ne', hden.ne']
            ring
      · have hu_ltβ : u < β := lt_of_le_of_ne hu_desc hu_atβ
        have hcomp0 : γ < 1 + α - u := by
          dsimp [α, β, γ, pi2LeftBreakpoint, pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at *
          linarith
        have hcomp1 : 1 + α - u < 1 := by
          linarith
        have hcomp_formula :
            example_6_23_pi2 t f (1 + α - u) = (1 - (1 + α - u)) / t := by
          simpa [γ] using
            unshifted_eq_on_rightOpenCell ht hft hf
              (show 1 + α - u ∈ Set.Ioo γ 1 by simpa [γ] using ⟨hcomp0, hcomp1⟩)
        calc
          example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u)
              = (1 - u + t - f) / t + (1 - (1 + α - u)) / t := by
                  rw [hu_formula, hshift₁, hshift₂, hcomp_formula]
          _ = 1 := by
            dsimp [α, pi2LeftBreakpoint]
            field_simp [ht.ne']
            ring
    · have hu_desc' : β < u := lt_of_not_ge hu_desc
      by_cases hu_central : u ≤ γ
      · -- The central cell is stable under the companion map `u ↦ 2 - f - u`.
        have hu_formula :
            example_6_23_pi2 t f u = u / (2 - f) := by
          simpa [β, γ] using
            unshifted_eq_on_centralCell ht hft hf
              (show u ∈ Set.Ioc β γ by simpa [β, γ] using ⟨hu_desc', hu_central⟩)
        have hshift₁ :
            example_6_23_pi2 t f (-f - u) = example_6_23_pi2 t f (α - u) := by
          have hper := example_6_23_pi2_periodic t f (-f - u)
          simpa [α, pi2LeftBreakpoint, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
            hper.symm
        have hshift₂ :
            example_6_23_pi2 t f (α - u) = example_6_23_pi2 t f (1 + α - u) := by
          have hper := example_6_23_pi2_periodic t f (α - u)
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hper.symm
        by_cases hu_atγ : u = γ
        · have hcomp_eq : 1 + α - u = β := by
            rw [hu_atγ]
            dsimp [α, β, γ, pi2LeftBreakpoint, pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]
            field_simp [hden.ne']
            ring
          have hcomp_formula :
              example_6_23_pi2 t f (1 + α - u) = (1 - (1 + α - u) + t - f) / t := by
            rw [hcomp_eq]
            simpa [α, β] using
              unshifted_eq_on_descendingCell ht hft hf
                (show β ∈ Set.Ioc α β by exact ⟨hαβ, le_rfl⟩)
          calc
            example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u)
                = u / (2 - f) + (1 - (1 + α - u) + t - f) / t := by
                    rw [hu_formula, hshift₁, hshift₂, hcomp_formula]
            _ = 1 := by
              rw [hu_atγ]
              dsimp [α, γ, pi2LeftBreakpoint, pi2MiddleRightBreakpoint]
              field_simp [ht.ne', h2f.ne', hden.ne']
              ring
        · have hu_ltγ : u < γ := lt_of_le_of_ne hu_central hu_atγ
          have hcomp_mem : 1 + α - u ∈ Set.Ioc β γ := by
            dsimp [α, β, γ, pi2LeftBreakpoint, pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at *
            constructor <;> linarith
          have hcomp_formula :
              example_6_23_pi2 t f (1 + α - u) = (1 + α - u) / (2 - f) := by
            simpa [β, γ] using unshifted_eq_on_centralCell ht hft hf hcomp_mem
          calc
            example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u)
                = u / (2 - f) + (1 + α - u) / (2 - f) := by
                    rw [hu_formula, hshift₁, hshift₂, hcomp_formula]
            _ = 1 := by
              dsimp [α, pi2LeftBreakpoint]
              field_simp [h2f.ne']
              ring
      · -- On the right cell, the companion point moves to the descending cell.
        have hu_formula :
            example_6_23_pi2 t f u = (1 - u) / t := by
          simpa [γ] using
            unshifted_eq_on_rightOpenCell ht hft hf
              (show u ∈ Set.Ioo γ 1 by simpa [γ] using ⟨lt_of_not_ge hu_central, hu1⟩)
        have hshift₁ :
            example_6_23_pi2 t f (-f - u) = example_6_23_pi2 t f (α - u) := by
          have hper := example_6_23_pi2_periodic t f (-f - u)
          simpa [α, pi2LeftBreakpoint, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
            hper.symm
        have hshift₂ :
            example_6_23_pi2 t f (α - u) = example_6_23_pi2 t f (1 + α - u) := by
          have hper := example_6_23_pi2_periodic t f (α - u)
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hper.symm
        have hcomp_mem : 1 + α - u ∈ Set.Ioc α β := by
          dsimp [α, β, γ, pi2LeftBreakpoint, pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint] at *
          constructor <;> linarith
        have hcomp_formula :
            example_6_23_pi2 t f (1 + α - u) = (1 - (1 + α - u) + t - f) / t := by
          simpa [α, β] using unshifted_eq_on_descendingCell ht hft hf hcomp_mem
        calc
          example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u)
              = (1 - u) / t + (1 - (1 + α - u) + t - f) / t := by
                  rw [hu_formula, hshift₁, hshift₂, hcomp_formula]
          _ = 1 := by
            dsimp [α, pi2LeftBreakpoint]
            field_simp [ht.ne']
            ring

/-- The symmetry equation extends from `[0, 1)` to all real arguments by `1`-periodicity. -/
theorem unshifted_symmetry
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    ∀ r : ℝ, example_6_23_pi2 t f r + example_6_23_pi2 t f (-f - r) = 1 := by
  intro r
  let u : ℝ := Int.fract r
  have hu0 : 0 ≤ u := by
    dsimp [u]
    exact Int.fract_nonneg r
  have hu1 : u < 1 := by
    dsimp [u]
    exact Int.fract_lt_one r
  have hr :
      example_6_23_pi2 t f r = example_6_23_pi2 t f u := by
    simpa [u] using unshifted_eq_fract t f r
  have hcomp :
      example_6_23_pi2 t f (-f - r) = example_6_23_pi2 t f (-f - u) := by
    have hper := (example_6_23_pi2_periodic t f).int_mul (-Int.floor r) (-f - u)
    have hrewrite : (-Int.floor r : ℝ) + (-f - u) = -f - r := by
      dsimp [u]
      have hr' : r = Int.fract r + (Int.floor r : ℝ) := by
        simpa [add_comm] using (Int.fract_add_floor r).symm
      linarith
    calc
      example_6_23_pi2 t f (-f - r) = example_6_23_pi2 t f ((-Int.floor r : ℝ) + (-f - u)) := by
        rw [hrewrite]
      _ = example_6_23_pi2 t f (-f - u) := by
        simpa [one_mul, add_assoc, add_left_comm, add_comm] using hper
  calc
    example_6_23_pi2 t f r + example_6_23_pi2 t f (-f - r)
        = example_6_23_pi2 t f u + example_6_23_pi2 t f (-f - u) := by rw [hr, hcomp]
    _ = 1 := unshifted_symmetryOnIco ht hft hf hu0 hu1

/-- The affine formula before extending with period one, in terms of the three interior
breakpoints. -/
private noncomputable abbrev unshiftedRaw (t f : ℝ) : ℝ → ℝ :=
  fun u ↦
    if u ≤ pi2LeftBreakpoint t f then
      u / (1 - f)
    else if u ≤ pi2MiddleLeftBreakpoint t f then
      (1 - u + t - f) / t
    else if u ≤ pi2MiddleRightBreakpoint t f then
      u / (2 - f)
    else
      (1 - u) / t

/-- The raw unit-interval formula for `π₂` is globally continuous because the adjacent affine
branches match at each breakpoint. -/
private theorem unshiftedRaw_continuous
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    Continuous (unshiftedRaw t f) := by
  let α : ℝ := pi2LeftBreakpoint t f
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  let g₁ : ℝ → ℝ := fun u ↦ u / (1 - f)
  let g₂ : ℝ → ℝ := fun u ↦ (1 - u + t - f) / t
  let g₃ : ℝ → ℝ := fun u ↦ u / (2 - f)
  let g₄ : ℝ → ℝ := fun u ↦ (1 - u) / t
  have hg₁ : Continuous g₁ := by
    fun_prop
  have hg₂ : Continuous g₂ := by
    fun_prop
  have hg₃ : Continuous g₃ := by
    fun_prop
  have hg₄ : Continuous g₄ := by
    fun_prop
  have h34 : Continuous (fun u : ℝ ↦ if u ≤ γ then g₃ u else g₄ u) := by
    -- The central and right affine models glue at `γ`.
    refine Continuous.if_le hg₃ hg₄ continuous_id continuous_const ?_
    intro u hu
    have huγ : u = γ := by
      simpa [γ] using hu
    subst huγ
    simpa [g₃, g₄, γ] using unshifted_middleRightBranchMatch ht hft hf
  have h23 :
      Continuous (fun u : ℝ ↦ if u ≤ β then g₂ u else if u ≤ γ then g₃ u else g₄ u) := by
    -- The descending and central affine models glue at `β`.
    refine Continuous.if_le hg₂ h34 continuous_id continuous_const ?_
    intro u hu
    have huβ : u = β := by
      simpa [β] using hu
    subst huβ
    have hβγ : β ≤ γ := (unshifted_breakpointOrder ht hft hf).2.2.1.le
    simp [g₂, g₃, β, γ, hβγ, unshifted_middleLeftBranchMatch ht hft hf]
  -- The left and descending affine models glue at `α`.
  refine Continuous.if_le hg₁ h23 continuous_id continuous_const ?_
  intro u hu
  have huα : u = α := by
    simpa [α] using hu
  subst huα
  have hαβ : α ≤ β := (unshifted_breakpointOrder ht hft hf).2.1.le
  simp [unshiftedRaw, g₁, g₂, α, β, hαβ, unshifted_leftBranchMatch ht hft hf]

/-- The raw unit-interval formula for `π₂` takes the expected endpoint values `0` and `0`. -/
private theorem unshiftedRaw_endpoints
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    unshiftedRaw t f 0 = 0 ∧ unshiftedRaw t f 1 = 0 := by
  let α : ℝ := pi2LeftBreakpoint t f
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  rcases unshifted_breakpointOrder ht hft hf with ⟨hα_pos, hαβ, hβγ, hγ_lt_one⟩
  have hzero : unshiftedRaw t f 0 = 0 := by
    -- At `0`, the first affine branch is active.
    simp [unshiftedRaw, α, hα_pos.le]
  have h1α : ¬ (1 : ℝ) ≤ α := by
    exact not_le.mpr (lt_trans hαβ (lt_trans hβγ hγ_lt_one))
  have h1β : ¬ (1 : ℝ) ≤ β := by
    exact not_le.mpr (lt_trans hβγ hγ_lt_one)
  have h1γ : ¬ (1 : ℝ) ≤ γ := by
    exact not_le.mpr hγ_lt_one
  have hone : unshiftedRaw t f 1 = 0 := by
    -- At `1`, the last affine branch is active and vanishes.
    simp [unshiftedRaw, α, β, γ, h1α, h1β, h1γ]
  exact ⟨hzero, hone⟩

/-- `π₂` is continuous because its raw unit-interval formula glues at `0` and `1`, so the periodic
extension through `Int.fract` is continuous. -/
theorem unshifted_continuous
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    Continuous (example_6_23_pi2 t f) := by
  -- The raw formula is continuous on the unit interval and its endpoint values agree, so
  -- composition with fractional part gives a continuous periodic extension.
  have hendpoints := unshiftedRaw_endpoints ht hft hf
  have hraw : ContinuousOn (unshiftedRaw t f) (Set.Icc (0 : ℝ) 1) :=
    (unshiftedRaw_continuous ht hft hf).continuousOn
  have hcomp : Continuous (unshiftedRaw t f ∘ Int.fract) :=
    hraw.comp_fract'' (hendpoints.1.trans hendpoints.2.symm)
  have heq : example_6_23_pi2 t f = unshiftedRaw t f ∘ Int.fract := by
    funext r
    exact example_6_23_pi2_apply t f r
  rw [heq]
  exact hcomp

/-- If `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, the unshifted period-one four-piece function is
nonnegative on `ℝ`. -/
theorem unshifted_nonneg
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    ∀ r : ℝ, 0 ≤ example_6_23_pi2 t f r := by
  intro r
  let u : ℝ := Int.fract r
  let α : ℝ := pi2LeftBreakpoint t f
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  have hu0 : 0 ≤ u := by
    simpa [u] using Int.fract_nonneg r
  have hu1 : u < 1 := by
    simpa [u] using Int.fract_lt_one r
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, h1f, h2f, _⟩
  rcases unshifted_breakpointOrder ht hft hf with ⟨hα_pos, hαβ, hβγ, _⟩
  rw [unshifted_eq_fract t f r]
  by_cases huα : u ≤ α
  · -- The left branch is a quotient of nonnegative quantities.
    rw [example_6_23_pi2_eq_on_leftCell ht hft hf
      (show u ∈ Set.Icc (0 : ℝ) (pi2LeftBreakpoint t f) by
        simpa [α] using ⟨hu0, huα⟩)]
    exact div_nonneg hu0 h1f.le
  · by_cases huβ : u ≤ β
    · -- The descending numerator is bounded below by its positive value at `β`.
      have hβ_pos : 0 < β := lt_trans hα_pos hαβ
      have hquot_pos : 0 < (1 - β + t - f) / t := by
        have hmatch := unshifted_middleLeftBranchMatch ht hft hf
        rw [show (1 - β + t - f) / t = β / (2 - f) by simpa [β] using hmatch]
        exact div_pos hβ_pos h2f
      have hnum_pos : 0 < 1 - β + t - f := by
        rcases (div_pos_iff.mp hquot_pos) with hpos | hneg
        · exact hpos.1
        · exact (not_lt_of_ge ht.le hneg.2).elim
      rw [unshifted_eq_on_descendingCell ht hft hf
        (show u ∈ Set.Ioc (pi2LeftBreakpoint t f) (pi2MiddleLeftBreakpoint t f) by
          simpa [α, β] using ⟨lt_of_not_ge huα, huβ⟩)]
      exact div_nonneg (by linarith) ht.le
    · by_cases huγ : u ≤ γ
      · -- The central branch has positive denominator.
        rw [unshifted_eq_on_centralCell ht hft hf
          (show u ∈ Set.Ioc (pi2MiddleLeftBreakpoint t f)
              (pi2MiddleRightBreakpoint t f) by
            simpa [β, γ] using ⟨lt_of_not_ge huβ, huγ⟩)]
        exact div_nonneg hu0 h2f.le
      · -- On the final branch, `u < 1` makes the numerator nonnegative.
        rw [unshifted_eq_on_rightOpenCell ht hft hf
          (show u ∈ Set.Ioo (pi2MiddleRightBreakpoint t f) 1 by
            simpa [γ] using ⟨lt_of_not_ge huγ, hu1⟩)]
        exact div_nonneg (sub_nonneg.mpr hu1.le) ht.le

/-- The descending affine formula extends to both endpoints of its cell. -/
theorem _root_.example_6_23_pi2_eq_on_closedDescendingCell
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu : u ∈ Set.Icc (pi2LeftBreakpoint t f) (pi2MiddleLeftBreakpoint t f)) :
    example_6_23_pi2 t f u = (1 - u + t - f) / t := by
  -- Away from the left endpoint, the existing half-open branch formula applies directly.
  by_cases hu_left : u = pi2LeftBreakpoint t f
  · subst u
    calc
      example_6_23_pi2 t f (pi2LeftBreakpoint t f) =
          pi2LeftBreakpoint t f / (1 - f) :=
        example_6_23_pi2_eq_on_leftCell ht hft hf
          ⟨(unshifted_breakpointOrder ht hft hf).1.le, le_rfl⟩
      _ = (1 - pi2LeftBreakpoint t f + t - f) / t :=
        unshifted_leftBranchMatch ht hft hf
  · exact unshifted_eq_on_descendingCell ht hft hf
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hu_left), hu.2⟩

/-- The final affine formula extends to the closed right cell. -/
theorem _root_.example_6_23_pi2_eq_on_closedRightCell
    {t f u : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu : u ∈ Set.Icc (pi2MiddleRightBreakpoint t f) 1) :
    example_6_23_pi2 t f u = (1 - u) / t := by
  -- The shared breakpoint and periodic endpoint are handled by their named value formulas.
  by_cases hu_left : u = pi2MiddleRightBreakpoint t f
  · subst u
    calc
      example_6_23_pi2 t f (pi2MiddleRightBreakpoint t f) =
          pi2MiddleRightBreakpoint t f / (2 - f) :=
        unshifted_value_at_middleRight ht hft hf
      _ = (1 - pi2MiddleRightBreakpoint t f) / t :=
        unshifted_middleRightBranchMatch ht hft hf
  · by_cases hu_right : u = 1
    · subst u
      simpa using (unshifted_keyValues ht hft hf).2.2
    · exact unshifted_eq_on_rightOpenCell ht hft hf
        ⟨lt_of_le_of_ne hu.1 (Ne.symm hu_left), lt_of_le_of_ne hu.2 hu_right⟩

/-- The four explicit cells have ordered endpoints. -/
private theorem unshifted_pieceLowerLeUpper
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    ∀ j : Fin 4,
      (![(0 : ℝ), pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
          pi2MiddleRightBreakpoint t f] : Fin 4 → ℝ) j ≤
        (![pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
          pi2MiddleRightBreakpoint t f, (1 : ℝ)] : Fin 4 → ℝ) j := by
  -- Each finite case is one adjacent inequality from the breakpoint ordering.
  intro j
  rcases unshifted_breakpointOrder ht hft hf with ⟨h0, h01, h12, h23⟩
  fin_cases j <;> simp <;> linarith

/-- The four consecutive cells cover the unit interval. -/
private theorem unshifted_pieceCover
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    Set.Icc (0 : ℝ) 1 ⊆
      ⋃ j : Fin 4,
        Set.Icc
          ((![(0 : ℝ), pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
              pi2MiddleRightBreakpoint t f] : Fin 4 → ℝ) j)
          ((![pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
              pi2MiddleRightBreakpoint t f, (1 : ℝ)] : Fin 4 → ℝ) j) := by
  intro x hx
  -- Choose the first cell whose upper endpoint contains `x`.
  by_cases hα : x ≤ pi2LeftBreakpoint t f
  · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simpa using ⟨hx.1, hα⟩
  by_cases hβ : x ≤ pi2MiddleLeftBreakpoint t f
  · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    have hαx : pi2LeftBreakpoint t f ≤ x := (lt_of_not_ge hα).le
    change pi2LeftBreakpoint t f ≤ x ∧ x ≤ pi2MiddleLeftBreakpoint t f
    exact ⟨hαx, hβ⟩
  by_cases hγ : x ≤ pi2MiddleRightBreakpoint t f
  · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
    simpa using ⟨le_of_not_ge hβ, hγ⟩
  · refine Set.mem_iUnion.mpr ⟨3, ?_⟩
    have hγx : pi2MiddleRightBreakpoint t f ≤ x := (lt_of_not_ge hγ).le
    change pi2MiddleRightBreakpoint t f ≤ x ∧ x ≤ 1
    exact ⟨hγx, hx.2⟩

/-- On each explicit cell, the unshifted four-piece function agrees with the recorded affine
formula. -/
private theorem unshifted_pieceEqAffine
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    ∀ (j : Fin 4) (x : ℝ),
      x ∈ Set.Icc
          ((![(0 : ℝ), pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
              pi2MiddleRightBreakpoint t f] : Fin 4 → ℝ) j)
          ((![pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
              pi2MiddleRightBreakpoint t f, (1 : ℝ)] : Fin 4 → ℝ) j) →
        example_6_23_pi2 t f x =
          (![(1 / (1 - f) : ℝ), -1 / t, 1 / (2 - f), -1 / t] : Fin 4 → ℝ) j * x +
            (![(0 : ℝ), (1 + t - f) / t, (0 : ℝ), 1 / t] : Fin 4 → ℝ) j := by
  intro j x hx
  -- Reduce the finite witness to the four already certified closed-cell formulas.
  fin_cases j
  · change x ∈ Set.Icc (0 : ℝ) (pi2LeftBreakpoint t f) at hx
    simp at ⊢
    simpa [div_eq_mul_inv, mul_comm] using example_6_23_pi2_eq_on_leftCell ht hft hf hx
  · change x ∈ Set.Icc (pi2LeftBreakpoint t f) (pi2MiddleLeftBreakpoint t f) at hx
    simp at ⊢
    rw [example_6_23_pi2_eq_on_closedDescendingCell ht hft hf hx]
    ring
  · change x ∈ Set.Icc (pi2MiddleLeftBreakpoint t f)
        (pi2MiddleRightBreakpoint t f) at hx
    simp at ⊢
    simpa [div_eq_mul_inv, mul_comm] using
      example_6_23_pi2_eq_on_closedCentralCell ht hft hf hx
  · change x ∈ Set.Icc (pi2MiddleRightBreakpoint t f) 1 at hx
    simp at ⊢
    rw [example_6_23_pi2_eq_on_closedRightCell ht hft hf hx]
    ring

/-- For `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, the unshifted four-piece function has a piecewise-
affine witness on `[0, 1]` with cells cut at its three breakpoints. -/
noncomputable abbrev unshifted_piecewiseOnUnitInterval
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    PiecewiseLinearOnInterval 0 1 (example_6_23_pi2 t f) :=
  { pieces := 4
    lower := ![(0 : ℝ), pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
      pi2MiddleRightBreakpoint t f]
    upper := ![pi2LeftBreakpoint t f, pi2MiddleLeftBreakpoint t f,
      pi2MiddleRightBreakpoint t f, (1 : ℝ)]
    slope := ![1 / (1 - f), -1 / t, 1 / (2 - f), -1 / t]
    intercept := ![(0 : ℝ), (1 + t - f) / t, (0 : ℝ), 1 / t]
    lower_le_upper := by as_aux_lemma => exact unshifted_pieceLowerLeUpper ht hft hf
    cover := by as_aux_lemma => exact unshifted_pieceCover ht hft hf
    eq_affine := by as_aux_lemma => exact unshifted_pieceEqAffine ht hft hf }

/-- Every breakpoint of the explicit four-cell witness is one of the five points `0`, `α`, `β`,
`γ`, or `1`. -/
theorem unshifted_witnessBreakpoint_cases
    {t f x : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hx : x ∈ (unshifted_piecewiseOnUnitInterval ht hft hf).breakpoints) :
    x = 0 ∨ x = pi2LeftBreakpoint t f ∨ x = pi2MiddleLeftBreakpoint t f ∨
      x = pi2MiddleRightBreakpoint t f ∨ x = 1 := by
  classical
  -- Unfold the finite endpoint set and read off the five possible values.
  simp only [unshifted_piecewiseOnUnitInterval,
    PiecewiseLinearOnInterval.breakpoints, Finset.mem_filter, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx.1 with ⟨j, hj⟩ | ⟨j, hj⟩
  · fin_cases j
    · have hx0 : x = 0 := by simpa using hj.symm
      exact Or.inl hx0
    · have hxα : x = pi2LeftBreakpoint t f := by simpa using hj.symm
      exact Or.inr (Or.inl hxα)
    · have hxβ : x = pi2MiddleLeftBreakpoint t f := by simpa using hj.symm
      exact Or.inr (Or.inr (Or.inl hxβ))
    · have hxγ : x = pi2MiddleRightBreakpoint t f := by simpa using hj.symm
      exact Or.inr (Or.inr (Or.inr (Or.inl hxγ)))
  · fin_cases j
    · have hxα : x = pi2LeftBreakpoint t f := by simpa using hj.symm
      exact Or.inr (Or.inl hxα)
    · have hxβ : x = pi2MiddleLeftBreakpoint t f := by simpa using hj.symm
      exact Or.inr (Or.inr (Or.inl hxβ))
    · have hxγ : x = pi2MiddleRightBreakpoint t f := by simpa using hj.symm
      exact Or.inr (Or.inr (Or.inr (Or.inl hxγ)))
    · have hx1 : x = 1 := by simpa using hj.symm
      exact Or.inr (Or.inr (Or.inr (Or.inr hx1)))

/-- The left breakpoint `α` is a downward corner, so `π₂` cannot be locally convex there. -/
private theorem unshifted_not_locallyConvexAt_leftBreakpoint
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    ¬ LocallyConvexAt (example_6_23_pi2 t f) (pi2LeftBreakpoint t f) := by
  rcases unshifted_breakpointOrder ht hft hf with ⟨h0α, hαβ, _, _⟩
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, h1f, _, _⟩
  -- The left positive slope is followed by the strictly negative descending slope.
  refine notLocallyConvexAt_of_affineSlopeDrop
    (mLeft := 1 / (1 - f)) (mRight := -1 / t)
    (cLeft := 0) (cRight := (1 + t - f) / t) h0α hαβ ?_ ?_ ?_
  · intro x hx
    rw [example_6_23_pi2_eq_on_leftCell ht hft hf hx]
    ring
  · intro x hx
    rw [example_6_23_pi2_eq_on_closedDescendingCell ht hft hf hx]
    ring
  · have hleftSlope : 0 < (1 / (1 - f) : ℝ) := one_div_pos.mpr h1f
    have ht_inv : 0 < (1 / t : ℝ) := one_div_pos.mpr ht
    have hrightSlope : (-1 / t : ℝ) < 0 := by
      calc
        (-1 / t : ℝ) = -(1 / t) := by ring
        _ < 0 := neg_lt_zero.mpr ht_inv
    linarith

/-- The right breakpoint `γ` is also a downward corner, so `π₂` cannot be locally convex there. -/
private theorem unshifted_not_locallyConvexAt_middleRight
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    ¬ LocallyConvexAt (example_6_23_pi2 t f) (pi2MiddleRightBreakpoint t f) := by
  rcases unshifted_breakpointOrder ht hft hf with ⟨_, _, hβγ, hγ1⟩
  rcases unshifted_parameterFacts ht hft hf with ⟨_, _, _, h2f, _⟩
  -- The positive central slope is followed by the strictly negative final slope.
  refine notLocallyConvexAt_of_affineSlopeDrop
    (mLeft := 1 / (2 - f)) (mRight := -1 / t)
    (cLeft := 0) (cRight := 1 / t) hβγ hγ1 ?_ ?_ ?_
  · intro x hx
    rw [example_6_23_pi2_eq_on_closedCentralCell ht hft hf hx]
    ring
  · intro x hx
    rw [example_6_23_pi2_eq_on_closedRightCell ht hft hf hx]
    ring
  · have hleftSlope : 0 < (1 / (2 - f) : ℝ) := one_div_pos.mpr h2f
    have ht_inv : 0 < (1 / t : ℝ) := one_div_pos.mpr ht
    have hrightSlope : (-1 / t : ℝ) < 0 := by
      calc
        (-1 / t : ℝ) = -(1 / t) := by ring
        _ < 0 := neg_lt_zero.mpr ht_inv
    linarith

/-- Among the intrinsic breakpoints, local convexity can only occur at the endpoints `0`, `1`, or
the middle-left breakpoint `β`. -/
theorem unshifted_locallyConvexBreakpoint_cases
    {t f x : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hx : PiecewiseLinearOnInterval.IsUnitBreakpoint (example_6_23_pi2 t f) x)
    (hconv : LocallyConvexAt (example_6_23_pi2 t f) x) :
    x = 0 ∨ x = 1 ∨ x = pi2MiddleLeftBreakpoint t f := by
  -- Every intrinsic breakpoint occurs in the explicit witness; discard the two downward
  -- corners by their nonconvexity certificates.
  have hx_checkpoint :=
    PiecewiseLinearOnInterval.IsUnitBreakpoint.mem_breakpointCheckpoints
      (hpiece := unshifted_piecewiseOnUnitInterval ht hft hf) hx
  have hx_cases :
      x = 0 ∨ x = 1 ∨
        x ∈ (unshifted_piecewiseOnUnitInterval ht hft hf).breakpoints := by
    simpa [PiecewiseLinearOnInterval.breakpointCheckpoints] using hx_checkpoint
  rcases hx_cases with hx0 | hx1 | hxraw
  · exact Or.inl hx0
  · exact Or.inr (Or.inl hx1)
  · rcases unshifted_witnessBreakpoint_cases ht hft hf hxraw with
      hx0 | hxα | hxβ | hxγ | hx1
    · exact Or.inl hx0
    · subst x
      exact (unshifted_not_locallyConvexAt_leftBreakpoint ht hft hf hconv).elim
    · exact Or.inr (Or.inr hxβ)
    · subst x
      exact
        (unshifted_not_locallyConvexAt_middleRight ht hft hf hconv).elim
    · exact Or.inr (Or.inl hx1)

/-- Subadditivity holds at every pair of intrinsic breakpoints where the four-piece function is
locally convex. -/
private theorem unshifted_subadditiveAtLocallyConvexBreakpoints
    {t f a b : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (ha : PiecewiseLinearOnInterval.IsUnitBreakpoint (example_6_23_pi2 t f) a)
    (hb : PiecewiseLinearOnInterval.IsUnitBreakpoint (example_6_23_pi2 t f) b)
    (hconv_a : LocallyConvexAt (example_6_23_pi2 t f) a)
    (hconv_b : LocallyConvexAt (example_6_23_pi2 t f) b) :
    example_6_23_pi2 t f (a + b) ≤
      example_6_23_pi2 t f a + example_6_23_pi2 t f b := by
  have hzero := (unshifted_keyValues ht hft hf).1
  have hone := (unshifted_keyValues ht hft hf).2.2
  have hperiodic := example_6_23_pi2_periodic t f
  rcases unshifted_locallyConvexBreakpoint_cases ht hft hf ha hconv_a with
    rfl | rfl | rfl
  · simpa [hzero]
  · rcases unshifted_locallyConvexBreakpoint_cases ht hft hf hb hconv_b with
      rfl | rfl | rfl
    · simpa [hzero] using le_of_eq (hperiodic 0)
    · simpa [hone] using le_of_eq (hperiodic 1)
    · simpa [add_comm, hone] using
        le_of_eq (hperiodic (pi2MiddleLeftBreakpoint t f))
  · rcases unshifted_locallyConvexBreakpoint_cases ht hft hf hb hconv_b with
      rfl | rfl | rfl
    · simpa [hzero]
    · simpa [hone] using le_of_eq (hperiodic (pi2MiddleLeftBreakpoint t f))
    · have hβγ := unshifted_two_mul_middleLeft_le_middleRight ht hft hf
      have hβ_nonneg : 0 ≤ pi2MiddleLeftBreakpoint t f :=
        (unshifted_breakpointOrder ht hft hf).1.le.trans
          (unshifted_breakpointOrder ht hft hf).2.1.le
      have hβ_mem :
          pi2MiddleLeftBreakpoint t f ∈
            Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) :=
        ⟨le_rfl, (unshifted_breakpointOrder ht hft hf).2.2.1.le⟩
      have h2β_mem :
          pi2MiddleLeftBreakpoint t f + pi2MiddleLeftBreakpoint t f ∈
            Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) := by
        constructor
        · linarith
        · simpa [two_mul] using hβγ
      rw [example_6_23_pi2_eq_on_closedCentralCell ht hft hf h2β_mem,
        example_6_23_pi2_eq_on_closedCentralCell ht hft hf hβ_mem]
      ring_nf
      exact le_rfl

/-- For `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, the unshifted period-one four-piece function is
subadditive on `ℝ`. The locally convex breakpoint checks reduce to the endpoint cases and the
middle-left breakpoint paired with itself. -/
theorem unshifted_subadditive
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    Function.Subadditive (example_6_23_pi2 t f) :=
  ReasLib.Optimization.IntegerProgramming.GomoryGroup.subadditive_of_locallyConvex_breakpoint_checks
    (example_6_23_pi2_periodic t f) (unshifted_continuous ht hft hf)
    (unshifted_nonneg ht hft hf) (unshifted_keyValues ht hft hf).1
    (unshifted_piecewiseOnUnitInterval ht hft hf)
    (unshifted_symmetry ht hft hf)
    (fun {a b} ha hb hconv_a hconv_b ↦
      unshifted_subadditiveAtLocallyConvexBreakpoints
        ht hft hf ha hb hconv_a hconv_b)

/-- In the weak parameter range, the unshifted four-piece function satisfies the subadditivity
inequality on pairs of points in `[0, 1)`. -/
private theorem unshifted_subadditiveOnIco
    {t f u v : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    example_6_23_pi2 t f (u + v) ≤ example_6_23_pi2 t f u + example_6_23_pi2 t f v :=
  unshifted_subadditive ht hft hf u v

/-- For `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, the unshifted four-piece function is minimal valid
for the scalar pure integer infinite relaxation at shift `f`. -/
theorem unshifted_isMinimal
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    pure_integer_minimal_valid_function_on_R f (example_6_23_pi2 t f) := by
  -- Apply the scalar facts coordinatewise on `Fin 1`.
  change pure_integer_minimal_valid_function (fun _ : Fin 1 ↦ f)
    (fun r : Fin 1 → ℝ ↦ example_6_23_pi2 t f (r 0))
  refine pure_integer_minimal_valid_function.of_subadditive_periodic_symmetry ?_ ?_ ?_ ?_ ?_
  · intro r
    simpa using unshifted_nonneg ht hft hf (r 0)
  · simpa using (unshifted_keyValues ht hft hf).1
  · intro r s
    simpa using unshifted_subadditive ht hft hf (r 0) (s 0)
  · intro r w
    have hper := (example_6_23_pi2_periodic t f).int_mul (w 0) (r 0)
    simpa [one_mul, add_comm, add_left_comm, add_assoc] using hper.symm
  · intro r
    simpa using unshifted_symmetry ht hft hf (r 0)

/-- After recentering the central cell at `β`, the four-piece function `π₂` is additive on the
shifted rectangle `[0, (γ - β)/2] × [0, (γ - β)/2]`. -/
theorem unshifted_centralShiftedAdditivityRectangle
    {t f u v : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    (hu :
      u ∈ Set.Icc (0 : ℝ)
        ((pi2MiddleRightBreakpoint t f - pi2MiddleLeftBreakpoint t f) / 2))
    (hv :
      v ∈ Set.Icc (0 : ℝ)
        ((pi2MiddleRightBreakpoint t f - pi2MiddleLeftBreakpoint t f) / 2)) :
    let β : ℝ := pi2MiddleLeftBreakpoint t f
    let γ : ℝ := pi2MiddleRightBreakpoint t f
    example_6_23_pi2 t f (β + u) + example_6_23_pi2 t f (β + v) =
      example_6_23_pi2 t f (β + u + v) + example_6_23_pi2 t f β := by
  dsimp only
  have hβγ := (unshifted_breakpointOrder ht hft hf).2.2.1
  have hβu :
      pi2MiddleLeftBreakpoint t f + u ∈
        Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) := by
    constructor <;> linarith [hu.1, hu.2]
  have hβv :
      pi2MiddleLeftBreakpoint t f + v ∈
        Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) := by
    constructor <;> linarith [hv.1, hv.2]
  have hβuv :
      pi2MiddleLeftBreakpoint t f + u + v ∈
        Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) := by
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hβ :
      pi2MiddleLeftBreakpoint t f ∈
        Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) :=
    ⟨le_rfl, hβγ.le⟩
  -- All four arguments lie in the same affine central cell, so the rectangle identity is
  -- ordinary cancellation of the common slope and intercept.
  rw [example_6_23_pi2_eq_on_closedCentralCell ht hft hf hβu,
    example_6_23_pi2_eq_on_closedCentralCell ht hft hf hβv,
    example_6_23_pi2_eq_on_closedCentralCell ht hft hf hβuv,
    example_6_23_pi2_eq_on_closedCentralCell ht hft hf hβ]
  ring

/-- For `0 < t`, `1 / 2 + t ≤ f`, and `f < 1`, the central projection coverage inequality is
equivalent to `2 / 3 + t ≤ f`. -/
theorem unshifted_centralCoverage_iff
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1) :
    pi2MiddleLeftBreakpoint t f ≤
        (pi2MiddleLeftBreakpoint t f + pi2MiddleRightBreakpoint t f) / 4 ↔
      2 / 3 + t ≤ f := by
  have hden : 0 < 2 - f + t := (unshifted_parameterFacts ht hft hf).2.2.2.2
  have htwo_sub_f : 0 < 2 - f := (unshifted_parameterFacts ht hft hf).2.2.2.1
  have hgapIdentity :
      4 * pi2MiddleLeftBreakpoint t f -
          (pi2MiddleLeftBreakpoint t f + pi2MiddleRightBreakpoint t f) =
        (2 - f) * (2 + 3 * t - 3 * f) / (2 - f + t) := by
    -- Clearing the positive common denominator exposes the exact missing parameter factor.
    dsimp [pi2MiddleLeftBreakpoint, pi2MiddleRightBreakpoint]
    field_simp [hden.ne']
    ring
  constructor
  · intro hcoverage
    have hquotientNonpos :
        (2 - f) * (2 + 3 * t - 3 * f) / (2 - f + t) ≤ 0 := by
      rw [← hgapIdentity]
      linarith
    have hproductNonpos : (2 - f) * (2 + 3 * t - 3 * f) ≤ 0 := by
      rw [div_le_iff₀ hden] at hquotientNonpos
      simpa only [zero_mul] using hquotientNonpos
    -- The first factor is positive, so coverage forces the stronger parameter inequality.
    nlinarith
  · intro hstrong
    have hlinearNonpos : 2 + 3 * t - 3 * f ≤ 0 := by
      linarith
    have hproductNonpos : (2 - f) * (2 + 3 * t - 3 * f) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htwo_sub_f.le hlinearNonpos
    have hquotientNonpos :
        (2 - f) * (2 + 3 * t - 3 * f) / (2 - f + t) ≤ 0 := by
      rw [div_le_iff₀ hden]
      simpa using hproductNonpos
    -- Reinsert the breakpoint identity and divide by the positive numeral `4`.
    rw [← hgapIdentity] at hquotientNonpos
    linarith

end FourPiecePeriodic
