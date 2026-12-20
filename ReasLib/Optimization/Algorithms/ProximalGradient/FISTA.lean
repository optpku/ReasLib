/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FISTA momentum and trajectories

FISTA takes a proximal-gradient step from an extrapolation of the two latest iterates.
The state stores these iterates and the momentum scalar, which starts at one and evolves
by the square-root recurrence. Scalar identities give its growth bound and the
coefficients used in extrapolation and objective-gap estimates.

The module defines trajectories for general positive curvature schedules and a
fixed-curvature version initialized by a proximal-gradient step. The restarted
trajectory repeats a fixed number of inner fixed-curvature steps from each outer point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

open scoped Gradient

/-- The standard FISTA momentum update `t ↦ (1 + √(1 + 4 t^2)) / 2`. -/
def fista_momentum_update (t : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * t ^ (2 : ℕ))) / 2

-- Proof sketch: this is immediate by unfolding the defining formula of
-- `fista_momentum_update`.
/-- Expanding `fista_momentum_update` yields the textbook formula
`(1 + √(1 + 4 t^2)) / 2`. -/
@[simp] theorem fista_momentum_update_eq (t : ℝ) :
    fista_momentum_update t =
      (1 + Real.sqrt (1 + 4 * t ^ (2 : ℕ))) / 2 :=
  rfl

/-- The FISTA momentum update increases every input by at least `1 / 2`. -/
theorem add_one_half_le_fista_momentum_update (t : ℝ) :
    t + 1 / 2 ≤ fista_momentum_update t := by
  -- Normalize the update formula to a single square-root lower bound.
  rw [fista_momentum_update_eq]
  suffices hsqrt : 2 * t ≤ Real.sqrt (1 + 4 * t ^ (2 : ℕ)) by
    nlinarith
  by_cases ht : t ≤ 0
  · -- For nonpositive inputs, the left-hand side is already nonpositive.
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + 4 * t ^ (2 : ℕ)) := Real.sqrt_nonneg _
    linarith
  · -- For nonnegative inputs, compare squares and use nonnegativity on both sides.
    have ht_nonneg : 0 ≤ t := by linarith
    have hrad_nonneg : 0 ≤ 1 + 4 * t ^ (2 : ℕ) := by positivity
    have hsq : (2 * t) ^ (2 : ℕ) ≤ (Real.sqrt (1 + 4 * t ^ (2 : ℕ))) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt hrad_nonneg]
      nlinarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + 4 * t ^ (2 : ℕ)) := Real.sqrt_nonneg _
    nlinarith

/-- The canonical FISTA momentum sequence `t₀ = 1`,
`t_(n+1) = (1 + √(1 + 4 t_n^2)) / 2`. -/
def fista_momentum_sequence : ℕ → ℝ
  | 0 => 1
  | n + 1 => fista_momentum_update (fista_momentum_sequence n)

/-- The canonical FISTA momentum sequence starts at `t₀ = 1`. -/
@[simp] theorem fista_momentum_sequence_zero :
    fista_momentum_sequence 0 = 1 :=
  rfl

/-- The canonical FISTA momentum sequence satisfies the FISTA update rule. -/
theorem fista_momentum_sequence_succ (n : ℕ) :
    fista_momentum_sequence (n + 1) =
      fista_momentum_update (fista_momentum_sequence n) :=
  rfl

-- Proof sketch: argue by induction on `k`. The base case is `t 0 = 1 = (0 + 2) / 2`. For the
-- induction step, use `hsucc` together with the owner-level estimate
-- `add_one_half_le_fista_momentum_update` to get `t (k + 1) ≥ t k + 1 / 2`; combining this with
-- the induction hypothesis yields the claimed lower bound at `k + 1`.
/-- If a real sequence starts at `t_0 = 1` and satisfies the FISTA momentum recursion
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, then `t_k ≥ (k + 2) / 2` for every natural index `k`. -/
theorem fista_momentum_sequence_lower_bound
    {t : ℕ → ℝ}
    (h0 : t 0 = 1)
    (hsucc : ∀ k : ℕ, t (k + 1) = fista_momentum_update (t k))
    (k : ℕ) :
    ((k : ℝ) + 2) / 2 ≤ t k := by
  induction k with
  | zero =>
      -- Reduce the base case to the prescribed initial value `t 0 = 1`.
      simp [h0]
  | succ k hk =>
      -- Rewrite the recurrence as the canonical half-step growth estimate.
      have hstep : t k + 1 / 2 ≤ t (k + 1) := by
        rw [hsucc]
        exact add_one_half_le_fista_momentum_update (t k)
      -- Re-express the target bound so it matches the induction hypothesis plus the half-step.
      calc
        (((k + 1 : ℕ) : ℝ) + 2) / 2 = (((k : ℝ) + 2) + 1) / 2 := by
          norm_num [Nat.cast_add, add_assoc, add_left_comm, add_comm]
        _ = ((k : ℝ) + 2) / 2 + 1 / 2 := by
          ring
        _ ≤ t k + 1 / 2 := by
          linarith
        _ ≤ t (k + 1) := hstep

/-- The scalar FISTA momentum sequence satisfies
`((n : ℝ) + 2)^2 ≤ 4 t_n^2`. -/
theorem fista_momentum_sequence_sq_lower_bound
    (n : ℕ) :
    ((n : ℝ) + 2) ^ (2 : ℕ) ≤ 4 * fista_momentum_sequence n ^ (2 : ℕ) := by
  have hlinear : (n : ℝ) + 2 ≤ 2 * fista_momentum_sequence n := by
    have hlower :=
      fista_momentum_sequence_lower_bound
        (t := fista_momentum_sequence)
        (h0 := fista_momentum_sequence_zero)
        (hsucc := fista_momentum_sequence_succ)
        n
    nlinarith [hlower]
  -- Square the standard linear lower bound on the momentum sequence.
  nlinarith [hlinear]

/-- The FISTA state consisting of the previous iterate, the current iterate, and the current
momentum parameter. -/
structure FISTAState (E : Type u) where
  xPrev : E
  xCur : E
  tCur : ℝ

section

variable {E : Type u}

/-- The initial FISTA state determined by the input point `x0`, with
`x^{-1} = x^0 = x0` and `t_0 = 1`. -/
def fista_initial_state (x0 : E) : FISTAState E :=
  { xPrev := x0
    xCur := x0
    tCur := 1 }

-- Proof sketch: unfold `fista_initial_state`; the current iterate field is definitionally the
-- initial point `x0`.
/-- The current iterate of the initial FISTA state is the input point `x0`. -/
@[simp] theorem fista_initial_state_xCur (x0 : E) :
    (fista_initial_state x0).xCur = x0 := by
  -- Unfold the initial state: its `xCur` field is definitionally `x0`.
  rfl

end

/-- The canonical momentum sequence stays above `1`. -/
lemma mfistaMomentum_one_le
    (n : ℕ) :
    (1 : ℝ) ≤ fista_momentum_sequence n := by
  have hlower :=
    fista_momentum_sequence_lower_bound
      (t := fista_momentum_sequence)
      (h0 := fista_momentum_sequence_zero)
      (hsucc := fista_momentum_sequence_succ)
      n
  have hone_le_half :
      (1 : ℝ) ≤ ((n : ℝ) + 2) / 2 := by
    nlinarith [show (0 : ℝ) ≤ n by exact_mod_cast Nat.zero_le n]
  exact le_trans hone_le_half hlower

/-- The FISTA momentum recursion satisfies
`t_(n+1)^2 - t_(n+1) = t_n^2`. -/
lemma mfistaMomentum_sq_sub_eq_prev_sq
    (n : ℕ) :
    fista_momentum_sequence (n + 1) ^ (2 : ℕ) -
        fista_momentum_sequence (n + 1) =
      fista_momentum_sequence n ^ (2 : ℕ) := by
  have hsucc := fista_momentum_sequence_succ n
  rw [fista_momentum_update_eq] at hsucc
  have hrad_nonneg :
      0 ≤ 1 + 4 * fista_momentum_sequence n ^ (2 : ℕ) := by
    positivity
  have hsqrt :
      Real.sqrt (1 + 4 * fista_momentum_sequence n ^ (2 : ℕ)) =
        2 * fista_momentum_sequence (n + 1) - 1 := by
    nlinarith [hsucc]
  have hsq :
      (Real.sqrt (1 + 4 * fista_momentum_sequence n ^ (2 : ℕ))) ^ (2 : ℕ) =
        (2 * fista_momentum_sequence (n + 1) - 1) ^ (2 : ℕ) := by
    simpa using congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) hsqrt
  rw [Real.sq_sqrt hrad_nonneg] at hsq
  nlinarith

/-- The reciprocal of the MFISTA momentum coefficient belongs to
`Set.Icc 0 1`. -/
lemma mfistaOneDivMomentum_memIcc
    (n : ℕ) :
    (1 / fista_momentum_sequence (n + 1) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  -- The momentum lower bound `t_(n+1) ≥ 1` controls the reciprocal coefficient.
  have hone_le :
      (1 : ℝ) ≤ fista_momentum_sequence (n + 1) :=
    mfistaMomentum_one_le (n + 1)
  have hpos :
      0 < fista_momentum_sequence (n + 1) := lt_of_lt_of_le zero_lt_one hone_le
  constructor
  · exact one_div_nonneg.mpr (le_of_lt hpos)
  · have hrecip_le :
        1 / fista_momentum_sequence (n + 1) ≤ 1 / (1 : ℝ) := by
      exact one_div_le_one_div_of_le zero_lt_one hone_le
    simpa using hrecip_le

/-- Every FISTA momentum reciprocal lies in the convex-combination
interval `[0, 1]`. -/
lemma fista_momentum_sequence_inv_mem_Icc (k : ℕ) :
    ((fista_momentum_sequence k)⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  cases k with
  | zero => simp [fista_momentum_sequence_zero]
  | succ n => simpa [one_div, Nat.succ_eq_add_one] using mfistaOneDivMomentum_memIcc n

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The FISTA trajectory residual relative to `yStar` has the equations
`u^0 = y^0 - yStar` and
`u^(k+1) = t_k y^(k+1) - (yStar + (t_k - 1) y^k)`. -/
def fista_trajectory_residual (y : ℕ → E) (yStar : E) : ℕ → E
  | 0 => y 0 - yStar
  | k + 1 =>
      (fista_momentum_sequence k : ℝ) • y (k + 1) -
        (yStar + (fista_momentum_sequence k - 1) • y k)

/-- Scaling the displacement from the shifted comparison point clears the
reciprocal coefficient and exposes the affine vector used in the Lyapunov balance. -/
lemma fista_smul_sub_comparison_point
    (y : ℕ → E) (yStar point : E) (k : ℕ) :
    let θ : ℝ := (fista_momentum_sequence k)⁻¹
    let c : E := θ • yStar + (1 - θ) • y k
    (fista_momentum_sequence k : ℝ) • (point - c) =
      (fista_momentum_sequence k : ℝ) • point -
        (yStar + (fista_momentum_sequence k - 1) • y k) := by
  have htk_pos : 0 < fista_momentum_sequence k := by
    exact lt_of_lt_of_le zero_lt_one (mfistaMomentum_one_le k)
  have hθ :
      (fista_momentum_sequence k : ℝ) * (fista_momentum_sequence k)⁻¹ = 1 := by
    exact mul_inv_cancel₀ htk_pos.ne'
  have hycoeff :
      (fista_momentum_sequence k : ℝ) * (1 - (fista_momentum_sequence k)⁻¹) =
        fista_momentum_sequence k - 1 := by
    calc
      (fista_momentum_sequence k : ℝ) * (1 - (fista_momentum_sequence k)⁻¹) =
          (fista_momentum_sequence k : ℝ) -
            (fista_momentum_sequence k : ℝ) * (fista_momentum_sequence k)⁻¹ := by
        ring
      _ = fista_momentum_sequence k - 1 := by rw [hθ]
  -- Expand the comparison point once before collecting the cleared scalar coefficients.
  dsimp
  rw [smul_sub, smul_add]
  simp_rw [smul_smul]
  rw [hθ, hycoeff]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The extrapolated point associated to a FISTA state `(x^(n-1), x^n, t_n)`, namely
`x^n + ((t_n - 1) / t_(n+1)) (x^n - x^(n-1))`. -/
def fista_extrapolated_point (state : FISTAState E) : E :=
  let tNext := fista_momentum_update state.tCur
  state.xCur + ((state.tCur - 1) / tNext) • (state.xCur - state.xPrev)

-- Proof sketch: unfold `fista_extrapolated_point`; the right-hand side is exactly the defining
-- FISTA extrapolation formula built from `x^(n-1)`, `x^n`, and `t_n`.
/-- Expanding `fista_extrapolated_point` gives the textbook extrapolation formula
`x^n + ((t_n - 1) / t_(n+1)) (x^n - x^(n-1))`. -/
@[simp] theorem fista_extrapolated_point_eq (state : FISTAState E) :
    fista_extrapolated_point state =
      let tNext := fista_momentum_update state.tCur
      state.xCur + ((state.tCur - 1) / tNext) • (state.xCur - state.xPrev) :=
  rfl

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → ℝ) (g : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

/-- One accelerated proximal-gradient state update at curvature `L`. It advances `xCur`
to `T_(L)(fista_extrapolated_point state)`, shifts the current iterate into `xPrev`,
and updates the momentum parameter. -/
def fista_state_update
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal) (state : FISTAState E) :
    FISTAState E :=
  let tNext := fista_momentum_update state.tCur
  let y := fista_extrapolated_point state
  { xPrev := state.xCur
    xCur := T[L; f, g] y
    tCur := tNext }

/-- One constant-stepsize FISTA update: extrapolate from the current state using the standard
momentum coefficient and apply the prox-gradient map `T_(L_f)` at that extrapolated point. -/
def fista_constant_stepsize_state_update
    (Lf : PosReal) (state : FISTAState E) :
    FISTAState E :=
  fista_state_update f g Lf state

-- Proof sketch: both definitions use the same extrapolated point `y` and the same momentum
-- update `tNext`; after unfolding, the two record expressions coincide field by field.
/-- When the curvature parameter is fixed to `L_f`, the general FISTA state update agrees with the
constant-stepsize FISTA update. -/
theorem fista_state_update_eq_constant_stepsize_state_update
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (Lf : PosReal) (state : FISTAState E) :
    fista_state_update f g Lf state =
      fista_constant_stepsize_state_update f g Lf state := by
  -- Unfold both updates: they are the same record built from the same `y` and `tNext`.
  rfl

-- Retain the private recurrence body so the public projections reduce after import.
set_option backward.privateInPublic true in
/-- The FISTA state `(x^(k-1), x^k, t_k)` paired with the extrapolated point
`y^k` used to form `x^(k+1)`. -/
private def fista_state_and_y
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) :
    ℕ → FISTAState E × E
  | 0 => (fista_initial_state x0, x0)
  | k + 1 =>
      let (state, yk) := fista_state_and_y f g x0 L k
      let tNext := fista_momentum_update state.tCur
      let xNext := T[L k; f, g] yk
      let nextState : FISTAState E :=
        { xPrev := state.xCur
          xCur := xNext
          tCur := tNext }
      let yNext := xNext + ((state.tCur - 1) / tNext) • (xNext - state.xCur)
      (nextState, yNext)

-- The public state sequence reduces to the first projection of the private recurrence.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- For a real-valued term `f`, a proper closed convex regularizer `g`,
an initial point `x^0 = x0`, and positive curvature estimates `L_k`, the FISTA recursion is the
state sequence whose companion internal recursion stores both the state `(x^(k-1), x^k, t_k)` and
the textbook extrapolated point `y^k`, starts from `(x^0, x^0, 1)` with `y^0 = x^0`, and then
evolves by the recurrences
`x^(k+1) = T_(L_k)(y^k)`, `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, and
`y^(k+1) = x^(k+1) + ((t_k - 1) / t_(k+1)) (x^(k+1) - x^k)`. -/
def fista
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) :
    ℕ → FISTAState E :=
  fun k ↦ (fista_state_and_y f g x0 L k).1

/-- The FISTA iterate `x^k`, namely the current iterate field of the `k`-th FISTA state. -/
def fista_x
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) (k : ℕ) : E :=
  (fista f g x0 L k).xCur

/-- The FISTA momentum parameter `t_k`, namely the momentum field of the `k`-th FISTA state. -/
def fista_t
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) (k : ℕ) : ℝ :=
  (fista f g x0 L k).tCur

-- The public extrapolate reduces to the second projection of the same private recurrence.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The FISTA extrapolated point `y^k` used to compute the next iterate. -/
def fista_y
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) (k : ℕ) : E :=
  (fista_state_and_y f g x0 L k).2

-- Proof sketch: unfold `fista` at the base index `0`; the initial state's current iterate is
-- definitionally `x0`.
/-- FISTA starts from the initial iterate `x^0 = x0`. -/
@[simp] theorem fista_x_zero
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) :
    fista_x f g x0 L 0 = x0 := by
  -- Evaluate the recursion at `0` and read off the initial state's current iterate.
  rfl

-- Proof sketch: unfold `fista` at the base index `0`; the initial state's momentum field is
-- definitionally `1`.
/-- The initial FISTA momentum parameter is `t_0 = 1`. -/
@[simp] theorem fista_t_zero
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) :
    fista_t f g x0 L 0 = 1 := by
  -- Evaluate the recursion at `0` and read off the initial momentum field.
  rfl

-- Proof sketch: at the initial state one has `x^{-1} = x^0 = x0` and `t_0 = 1`, so the
-- extrapolation coefficient vanishes and the extrapolated point reduces to `x0`.
/-- The initial FISTA extrapolated point satisfies `y^0 = x^0 = x0`. -/
@[simp] theorem fista_y_zero
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) :
    fista_y f g x0 L 0 = x0 := by
  -- The companion recursion stores `y^0 = x0` in its second component.
  rfl

-- Proof sketch: unfold `fista` at `k + 1`; by definition, the current iterate field of the
-- updated state is the prox-gradient point `T_(L_k)(y^k)`.
/-- Each FISTA successor iterate satisfies
`x^(k+1) = T_(L_k)(y^k)`. -/
theorem fista_x_succ
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) (k : ℕ) :
    fista_x f g x0 L (k + 1) =
      T[L k; f, g] (fista_y f g x0 L k) := by
  -- Unfold the successor clause of the recursion: `x^(k+1)` is the stored prox-gradient point.
  rfl

-- Proof sketch: unfold `fista` at `k + 1`; the updated state's momentum field is
-- `fista_momentum_update t_k` by definition.
/-- The FISTA momentum sequence satisfies
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`. -/
theorem fista_t_succ
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) (k : ℕ) :
    fista_t f g x0 L (k + 1) =
      fista_momentum_update (fista_t f g x0 L k) := by
  -- Unfold the successor clause of the recursion: the new momentum is `fista_momentum_update t_k`.
  rfl

/-- For any initial point and positive curvature schedule, the FISTA trajectory's momentum
at index `k` is the scalar FISTA momentum sequence at `k`. -/
theorem fista_t_eq_momentum_sequence (x0 : E) (L : ℕ → PosReal) (k : ℕ) :
    fista_t f g x0 L k = fista_momentum_sequence k := by
  induction k with
  | zero => rw [fista_t_zero, fista_momentum_sequence_zero]
  | succ k ih => rw [fista_t_succ, fista_momentum_sequence_succ, ih]

section

variable {f g}

/-- For a real-valued term `f` and a proper lower semicontinuous convex regularizer `g`,
the FISTA trajectory from `x0` with positive curvature parameters `L` has momentum
`fista_t f g x0 L k ≥ (k + 2) / 2` at every natural index `k`. -/
theorem fista_t_lower_bound
    (x0 : E) (L : ℕ → PosReal) (k : ℕ) :
    ((k : ℝ) + 2) / 2 ≤ fista_t f g x0 L k := by
  -- Specialize the generic scalar recurrence bound to the canonical FISTA momentum sequence.
  simpa using
    fista_momentum_sequence_lower_bound
      (t := fun n ↦ fista_t f g x0 L n)
      (h0 := fista_t_zero f g x0 L)
      (hsucc := fun n ↦ fista_t_succ f g x0 L n)
      k

end

-- Proof sketch: unfold the companion internal recursion at `k + 1`; the stored extrapolated point
-- is definitionally the textbook formula built from `x^(k+1)`, `x^k`, `t_k`, and `t_(k+1)`.
/-- The FISTA extrapolated sequence satisfies
`y^(k+1) = x^(k+1) + ((t_k - 1) / t_(k+1)) (x^(k+1) - x^k)`. -/
theorem fista_y_succ
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) (k : ℕ) :
    fista_y f g x0 L (k + 1) =
      fista_x f g x0 L (k + 1) +
        ((fista_t f g x0 L k - 1) / fista_t f g x0 L (k + 1)) •
          (fista_x f g x0 L (k + 1) - fista_x f g x0 L k) := by
  -- Unfold the stored `yNext` field and rewrite it through the public `x` and `t` views.
  rfl

/-- The constant-stepsize FISTA state sequence started from `x^{-1} = z`,
`x^0 = T_(L_f)(z)`, and `t_0 = 1`. -/
def fista_constant_stepsize
    (Lf : PosReal) (z : E) :
    ℕ → FISTAState E
  | 0 =>
      { xPrev := z
        xCur := T[Lf; f, g] z
        tCur := 1 }
  | n + 1 => fista_constant_stepsize_state_update f g Lf (fista_constant_stepsize Lf z n)

/-- The constant-stepsize FISTA state sequence starts from
`(x^{-1}, x^0, t_0) = (z, T_(L_f)(z), 1)`. -/
@[simp] theorem fista_constant_stepsize_zero
    (Lf : PosReal) (z : E) :
    fista_constant_stepsize f g Lf z 0 =
      { xPrev := z
        xCur := T[Lf; f, g] z
        tCur := 1 } :=
  rfl

/-- The constant-stepsize FISTA state sequence evolves by the one-step update from the previous
state. -/
theorem fista_constant_stepsize_succ
    (Lf : PosReal) (z : E) (n : ℕ) :
    fista_constant_stepsize f g Lf z (n + 1) =
      fista_constant_stepsize_state_update f g Lf (fista_constant_stepsize f g Lf z n) :=
  rfl

/-- The constant-stepsize FISTA iterate family `x^n`. -/
def fista_constant_stepsize_x
    (Lf : PosReal) (z : E) (n : ℕ) : E :=
  (fista_constant_stepsize f g Lf z n).xCur

/-- The constant-stepsize FISTA extrapolated family `y^n`. -/
def fista_constant_stepsize_y
    (Lf : PosReal) (z : E) (n : ℕ) : E :=
  fista_extrapolated_point (fista_constant_stepsize f g Lf z n)

-- Proof sketch: unfold `fista_constant_stepsize` at `0`; the current iterate of the initial
-- state is definitionally `T_(L_f)(z)`.
/-- The constant-stepsize FISTA iterate family starts at `x^0 = T_(L_f)(z)`. -/
@[simp] theorem fista_constant_stepsize_x_zero
    (Lf : PosReal) (z : E) :
    fista_constant_stepsize_x f g Lf z 0 =
      T[Lf; f, g] z :=
  rfl

-- Proof sketch: at the initialized state, `t_0 = 1`, so the extrapolation coefficient vanishes
-- and `y^0 = x^0`.
/-- The constant-stepsize FISTA extrapolated family starts from `y^0 = x^0 = T_(L_f)(z)`. -/
@[simp] theorem fista_constant_stepsize_y_zero
    (Lf : PosReal) (z : E) :
    fista_constant_stepsize_y f g Lf z 0 =
      T[Lf; f, g] z := by
  simp [fista_constant_stepsize_y, fista_extrapolated_point, fista_momentum_update]

-- Proof sketch: unfold `fista_constant_stepsize` at `n + 1`; the updated state's current iterate
-- is definitionally the prox-gradient point `T_(L_f)(y^n)`.
/-- Each constant-stepsize FISTA successor iterate satisfies
`x^(n+1) = T_(L_f)(y^n)`. -/
theorem fista_constant_stepsize_x_succ
    (Lf : PosReal) (z : E) (n : ℕ) :
    fista_constant_stepsize_x f g Lf z (n + 1) =
      T[Lf; f, g] (fista_constant_stepsize_y f g Lf z n) :=
  rfl

/-- The momentum field stored in a constant-stepsize FISTA state agrees with the canonical FISTA momentum sequence. -/
theorem fista_constant_stepsize_tCur_eq
    (Lf : PosReal) (z : E) (n : ℕ) :
    (fista_constant_stepsize f g Lf z n).tCur =
      fista_momentum_sequence n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      simp [fista_constant_stepsize, fista_constant_stepsize_state_update,
        fista_state_update, fista_momentum_sequence_succ, ih]

-- Proof sketch: unfold `fista_constant_stepsize` at `n + 1`; the extrapolated point of the
-- updated state is definitionally the standard FISTA formula built from `x^(n+1)`, `x^n`, and
-- the canonical momentum values `fista_momentum_sequence (n + 1)` and
-- `fista_momentum_sequence (n + 2)`.
/-- The constant-stepsize FISTA extrapolated family satisfies
`y^(n+1) = x^(n+1) + ((t_(n+1) - 1) / t_(n+2)) (x^(n+1) - x^n)`, where `t_n` is the canonical
FISTA momentum sequence `fista_momentum_sequence`. -/
theorem fista_constant_stepsize_y_succ
    (Lf : PosReal) (z : E) (n : ℕ) :
    fista_constant_stepsize_y f g Lf z (n + 1) =
      fista_constant_stepsize_x f g Lf z (n + 1) +
        ((fista_momentum_sequence (n + 1) - 1) /
            fista_momentum_sequence (n + 2)) •
          (fista_constant_stepsize_x f g Lf z (n + 1) - fista_constant_stepsize_x f g Lf z n) :=
    by
  rw [fista_constant_stepsize_y, fista_extrapolated_point_eq]
  rw [fista_constant_stepsize_succ]
  simp only [fista_constant_stepsize_state_update, fista_state_update, fista_constant_stepsize_x]
  have ht : (fista_constant_stepsize f g Lf z n).tCur = fista_momentum_sequence n :=
    fista_constant_stepsize_tCur_eq f g Lf z n
  rw [ht]
  rw [← fista_momentum_sequence_succ n, ← fista_momentum_sequence_succ (n + 1)]
  rw [fista_constant_stepsize_succ]
  simp only [fista_constant_stepsize_state_update, fista_state_update]

/-- Given an input point `z^{-1}` and a positive integer restart length `N`,
the restarted FISTA sequence is defined by `z^0 = T_(L_f)(z^{-1})` and
`z^(k+1) = x^N`, where `x^N` is the `N`th constant-stepsize FISTA iterate started from `z^k`. -/
def restarted_fista
    (Lf : PosReal) (zMinusOne : E) (N : ℕ+) : ℕ → E
  | 0 => T[Lf; f, g] zMinusOne
  | k + 1 =>
      fista_constant_stepsize_x f g Lf (restarted_fista Lf zMinusOne N k) N

/-- Expanding `restarted_fista` yields its defining restarted-FISTA recursion. -/
theorem restarted_fista_def
    (Lf : PosReal) (zMinusOne : E) (N : ℕ+) :
    restarted_fista f g Lf zMinusOne N 0 = T[Lf; f, g] zMinusOne ∧
      ∀ k, restarted_fista f g Lf zMinusOne N (k + 1) =
        fista_constant_stepsize_x f g Lf (restarted_fista f g Lf zMinusOne N k) N :=
  by
  constructor
  · simp [restarted_fista]
  · intro k
    simp [restarted_fista]

-- Proof sketch: unfold the recursive definition of `restarted_fista` at the base index `0`.
/-- The restarted FISTA sequence starts at `z^0 = T_(L_f)(z^{-1})`. -/
@[simp] theorem restarted_fista_zero
    (Lf : PosReal) (zMinusOne : E) (N : ℕ+) :
    restarted_fista f g Lf zMinusOne N 0 =
      T[Lf; f, g] zMinusOne :=
  rfl

-- Proof sketch: unfold the recursive definition of `restarted_fista` at `k + 1`; the next outer
-- restart point is the `N`th inner iterate of the constant-stepsize FISTA family started from
-- `z^k`.
/-- Each restarted FISTA outer iterate `z^(k+1)` is the `N`th inner constant-stepsize FISTA
iterate started from the previous restart point `z^k`. -/
@[simp] theorem restarted_fista_succ
    (Lf : PosReal) (zMinusOne : E) (N : ℕ+) (k : ℕ) :
    restarted_fista f g Lf zMinusOne N (k + 1) =
      fista_constant_stepsize_x f g Lf (restarted_fista f g Lf zMinusOne N k) N :=
  rfl

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {Lf : PosReal}

/-- At fixed curvature `Lf`, the constant-stepsize FISTA iterate at index `k` agrees
with generic FISTA at index `k + 1` under the constant schedule. The constant-stepsize
recurrence starts at the first proximal-gradient step from `z`, while generic FISTA
starts at `z`. -/
theorem constantStepsizeIterateEqFistaFromFirstProx
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)]
    (z : E) (k : ℕ) :
    fista_constant_stepsize_x f g Lf z k =
      fista_x f g z (fun _ ↦ Lf) (k + 1) := by
  have ht := fista_t_eq_momentum_sequence f g z (fun _ ↦ Lf)
  -- Synchronize both the iterate and extrapolated point with the one-index shift.
  have hviews :
      ∀ m : ℕ,
        fista_constant_stepsize_x f g Lf z m =
            fista_x f g z (fun _ ↦ Lf) (m + 1) ∧
          fista_constant_stepsize_y f g Lf z m =
            fista_y f g z (fun _ ↦ Lf) (m + 1) := by
    intro m
    induction m with
    | zero =>
        constructor
        · -- The first constant-stepsize iterate is exactly the first positive
          -- generic FISTA iterate.
          rw [fista_constant_stepsize_x_zero, fista_x_succ, fista_y_zero]
        · -- The first extrapolated points also agree because the generic first
          -- correction vanishes.
          rw [fista_constant_stepsize_y_zero, fista_y_succ, fista_x_zero,
            fista_x_succ, fista_y_zero, ht 0, ht 1]
          simp
    | succ m ih =>
        rcases ih with ⟨hx, hy⟩
        constructor
        · -- Matching extrapolated points gives the same next prox-gradient iterate.
          rw [fista_constant_stepsize_x_succ, fista_x_succ, hy]
        · -- Matching consecutive iterates and momenta makes the extrapolated-point formulas agree.
          have hxNext :
              fista_constant_stepsize_x f g Lf z (m + 1) =
                fista_x f g z (fun _ ↦ Lf) (m + 1 + 1) := by
            rw [fista_constant_stepsize_x_succ, fista_x_succ, hy]
          rw [fista_constant_stepsize_y_succ, fista_y_succ, hxNext, hx, ht (m + 1), ht (m + 2)]
  simpa [Nat.add_comm] using (hviews k).1

end
