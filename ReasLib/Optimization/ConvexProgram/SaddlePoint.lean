/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Coordinate
public import ReasLib.Optimization.ConvexProgram.KuhnTucker
public import ReasLib.Data.EReal.SaddlePoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lagrangian saddle points of ordinary convex programs

A saddle point of the coordinate Lagrangian maximizes over multipliers at the
given primal point and minimizes over primal points at the given multiplier.
When the ambient constraint set is nonempty, such a pair consists exactly of
a Kuhn–Tucker multiplier and a primal optimum.

The module also characterizes saddle points by primal feasibility, nonnegative
inequality multipliers, complementary slackness, and stationarity. Stationarity
means that zero belongs to the subdifferential of the weighted objective plus
the extended indicator of the ambient constraint set.
-/

public section

open scoped BigOperators

namespace BookOrdinaryConvexProgram

/-- A saddle point maximizes the coordinate Lagrangian in the multiplier variable
at `xBar` and minimizes it in the primal variable at `uBar`. -/
@[expose] def IsLagrangianSaddlePoint {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (uBar : Fin m → ℝ) (xBar : Fin n → ℝ) : Prop :=
  IsSaddlePoint P.lagrangianAtCoordinates uBar xBar

/-- The textbook stationarity set for an ordinary convex program, realized as the subdifferential
at `x` of the indicator-extended Kuhn--Tucker objective `δ_C + f₀ + ∑ᵢ λᵢ fᵢ`, where
`C = P.constraintSet`. This packages the ambient constraint contribution into the
subdifferential and is equivalent to omitting every constraint term with zero multiplier in the
formal sum. -/
@[expose] noncomputable def kuhnTuckerStationaritySet
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (P.extendedKuhnTuckerObjective lambda) x)

/-- The explicit Kuhn--Tucker conditions for a candidate saddle point. They consist of primal
feasibility in `P.constraintSet`, complementary slackness and sign conditions for the inequality
constraints, the equality constraints, and the textbook stationarity condition
`0 ∈ ∂(δ_C + f₀ + ∑ᵢ λᵢ fᵢ)(x)` with `C = P.constraintSet`, equivalently the stationarity rule
obtained by omitting every constraint term with zero multiplier from the formal sum. -/
@[expose] noncomputable def SatisfiesKuhnTuckerPointConditions
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ P.constraintSet ∧
    (∀ i : Fin r,
      0 ≤ P.inequalityMultipliers lambda i ∧
        P.inequalityConstraint i x ≤ 0 ∧
        P.inequalityMultipliers lambda i * P.inequalityConstraint i x = 0) ∧
    (∀ i : Fin (m - r), P.equalityConstraint i x = 0) ∧
    (0 : Fin n → ℝ) ∈ P.kuhnTuckerStationaritySet lambda x

private theorem coordinateLagrangian_top {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ) {x : Fin n → ℝ}
    (hx : x ∉ P.constraintSet) : P.lagrangianAtCoordinates u x = ⊤ := by
  simp [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, asOrdinaryConvexProgram, hx]

private theorem coordinateLagrangian_bot {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ P.constraintSet) (hu : u ∉ P.lagrangeMultiplierSet) :
    P.lagrangianAtCoordinates u x = ⊥ := by
  have hu' : ¬ (∀ i : Fin r, 0 ≤ P.inequalityMultipliers u i) := hu
  simp [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, asOrdinaryConvexProgram,
    splitMultipliers, hx, hu']

private theorem coordinateLagrangian_coe {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ P.constraintSet) (hu : u ∈ P.lagrangeMultiplierSet) :
    P.lagrangianAtCoordinates u x = (P.kuhnTuckerObjective u x : EReal) :=
  (P.lagrangianAtCoordinates_eq_extendedObjective u hu x).trans
    (P.extendedKuhnTuckerObjective_of_mem u hx)

/-- On a nonempty ambient set, Lagrangian saddle points are exactly the points
satisfying the explicit Kuhn–Tucker conditions. -/
theorem isLagrangianSaddlePoint_iff_pointConditions
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hconstraint_nonempty : P.constraintSet.Nonempty)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    P.IsLagrangianSaddlePoint uStar x ↔
      P.SatisfiesKuhnTuckerPointConditions uStar x := by
  change ((∀ u, P.lagrangianAtCoordinates u x ≤ P.lagrangianAtCoordinates uStar x) ∧
    (∀ z, P.lagrangianAtCoordinates uStar x ≤ P.lagrangianAtCoordinates uStar z)) ↔ _
  constructor
  · intro hsaddle
    have hmax : ∀ u : Fin m → ℝ, P.lagrangianAtCoordinates u x ≤ P.lagrangianAtCoordinates uStar x := hsaddle.1
    have hmin : ∀ z : Fin n → ℝ, P.lagrangianAtCoordinates uStar x ≤ P.lagrangianAtCoordinates uStar z := hsaddle.2
    -- First show `x ∈ P.constraintSet`, using a feasible witness to contradict `⊤` at `x`.
    have hxC : x ∈ P.constraintSet := by
      by_contra hxC
      rcases hconstraint_nonempty with ⟨y, hyC⟩
      have htop_le : (⊤ : EReal) ≤ P.lagrangianAtCoordinates uStar y := by
        -- Rewrite `P.lagrangianAtCoordinates uStar x` to `⊤` under the hypothesis `x ∉ C`.
        simpa only [coordinateLagrangian_top P uStar hxC] using hmin y
      -- But at a point `y ∈ C`, the Lagrangian is never `⊤`.
      have hne : P.lagrangianAtCoordinates uStar y ≠ (⊤ : EReal) := by
        by_cases hu : uStar ∈ P.lagrangeMultiplierSet
        · -- In this branch the value is a real coercion.
          have : P.lagrangianAtCoordinates uStar y = (P.kuhnTuckerObjective uStar y : EReal) := by
            exact coordinateLagrangian_coe P uStar hyC hu
          intro hEq
          have : (⊤ : EReal) = (P.kuhnTuckerObjective uStar y : EReal) := by simpa [this] using hEq
          exact (EReal.top_ne_coe (P.kuhnTuckerObjective uStar y)) this
        · -- Otherwise the value is `⊥`.
          have : P.lagrangianAtCoordinates uStar y = (⊥ : EReal) := by
            exact coordinateLagrangian_bot P uStar hyC hu
          intro hEq
          simpa [this] using hEq
      exact hne (top_le_iff.mp htop_le)
    -- Next show `uStar ∈ P.lagrangeMultiplierSet` by testing against the zero multiplier.
    have huStar : uStar ∈ P.lagrangeMultiplierSet := by
      by_contra huStar
      let u0 : Fin m → ℝ := fun _ => 0
      have hu0 : u0 ∈ P.lagrangeMultiplierSet := by
        intro i
        simp [u0, BookOrdinaryConvexProgram.lagrangeMultiplierSet,
          BookOrdinaryConvexProgram.inequalityMultipliers]
      have hle : P.lagrangianAtCoordinates u0 x ≤ P.lagrangianAtCoordinates uStar x := hmax u0
      have hL0 : P.lagrangianAtCoordinates u0 x = (P.kuhnTuckerObjective u0 x : EReal) := by
        exact coordinateLagrangian_coe P u0 hxC hu0
      have hLStar : P.lagrangianAtCoordinates uStar x = (⊥ : EReal) := by
        exact coordinateLagrangian_bot P uStar hxC huStar
      have : P.lagrangianAtCoordinates u0 x = (⊥ : EReal) := by
        -- Anything below `⊥` must equal `⊥`.
        have hle' : P.lagrangianAtCoordinates u0 x ≤ (⊥ : EReal) := by
          simpa [hLStar] using hle
        exact le_bot_iff.mp hle'
      -- But `P.lagrangianAtCoordinates u0 x` is a real coercion, contradiction.
      have : (P.kuhnTuckerObjective u0 x : EReal) = (⊥ : EReal) := by simpa [hL0] using this
      exact (EReal.coe_ne_bot (P.kuhnTuckerObjective u0 x)) this
    -- The nonnegativity conditions in the point-conditions package come directly from `huStar`.
    have huStar_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers uStar i := by
      simpa [BookOrdinaryConvexProgram.lagrangeMultiplierSet] using huStar
    -- Feasibility of each inequality constraint follows by increasing a single multiplier.
    have hineq_feas : ∀ i : Fin r, P.inequalityConstraint i x ≤ 0 := by
      intro i
      let j : Fin m := Fin.castLE P.inequalityCount_le_constraintCount i
      let uPlus : Fin m → ℝ := Function.update uStar j (uStar j + 1)
      have huPlus : uPlus ∈ P.lagrangeMultiplierSet := by
        intro k
        by_cases hk : k = i
        · -- Keep the outer index `i` in scope; use `hk` only for rewriting.
          have hone : (0 : ℝ) ≤ 1 := by norm_num
          have hnonneg : 0 ≤ uStar j + 1 := add_nonneg (huStar_nonneg i) hone
          -- The updated inequality multiplier is exactly `uStar j + 1`.
          simpa [hk, BookOrdinaryConvexProgram.inequalityMultipliers, uPlus, j, Function.update] using hnonneg
        · have hne :
              Fin.castLE P.inequalityCount_le_constraintCount k ≠ j := by
            intro hEq
            exact hk ((Fin.castLE_inj).1 hEq)
          -- All other inequality multipliers agree with `uStar`.
          simpa [BookOrdinaryConvexProgram.inequalityMultipliers, uPlus, Function.update, hne] using
            huStar_nonneg k
      have hle : P.lagrangianAtCoordinates uPlus x ≤ P.lagrangianAtCoordinates uStar x := hmax uPlus
      have hLPlus :
          P.lagrangianAtCoordinates uPlus x = (P.kuhnTuckerObjective uPlus x : EReal) := by
        exact coordinateLagrangian_coe P uPlus hxC huPlus
      have hLStar :
          P.lagrangianAtCoordinates uStar x = (P.kuhnTuckerObjective uStar x : EReal) := by
        exact coordinateLagrangian_coe P uStar hxC huStar
      have hreal_le :
          P.kuhnTuckerObjective uPlus x ≤ P.kuhnTuckerObjective uStar x := by
        -- Compare real numbers after rewriting the `EReal` inequality.
        have hle' :
            (P.kuhnTuckerObjective uPlus x : EReal) ≤ (P.kuhnTuckerObjective uStar x : EReal) := by
          simpa [hLPlus, hLStar] using hle
        exact EReal.coe_le_coe_iff.1 hle'
      -- Use the update formula with `b = uStar j + 1` to isolate `f_i(x)`.
      have hupdate :=
        kuhnTuckerObjective_update_inequality
          P uStar i (uStar j + 1) x
      -- Rearrange and finish by linear arithmetic.
      have : P.inequalityConstraint i x ≤ 0 := by
        -- `hupdate` rewrites `kuhnTuckerObjective uPlus x` as `kuhnTuckerObjective uStar x + f_i(x)`.
        -- Then `hreal_le` forces `f_i(x) ≤ 0`.
        -- (We use `j = castLE ... i` to identify the multiplier component.)
        have hmult :
            P.inequalityMultipliers uStar i = uStar j := by
          rfl
        -- Substitute the update identity and simplify.
        -- The coefficient `(uStar j + 1 - uStar j)` is `1`.
        have hreal_le' :
            P.kuhnTuckerObjective uStar x + P.inequalityConstraint i x ≤
              P.kuhnTuckerObjective uStar x := by
          -- Replace the left-hand side by `kuhnTuckerObjective uPlus x`.
          have : P.kuhnTuckerObjective uPlus x =
              P.kuhnTuckerObjective uStar x +
                ((uStar j + 1) - P.inequalityMultipliers uStar i) * P.inequalityConstraint i x := by
            simpa [uPlus, j] using hupdate
          -- Use the computed real inequality.
          -- After rewriting, it becomes a direct `linarith` goal.
          -- Route correction: `ring` handles the coefficient normalization cleanly.
          -- (No extra convexity assumptions are used here; it is pure algebra.)
          -- Convert `hreal_le` using the identity above.
          have : P.kuhnTuckerObjective uStar x +
              ((uStar j + 1) - P.inequalityMultipliers uStar i) * P.inequalityConstraint i x ≤
                P.kuhnTuckerObjective uStar x := by
            simpa [this] using hreal_le
          -- Normalize the scalar coefficient to `1`.
          simpa [hmult] using this
        linarith
      exact this
    -- Equality constraints follow by varying the unconstrained equality multipliers in both signs.
    have heq_feas : ∀ j : Fin (m - r), P.equalityConstraint j x = 0 := by
      intro j
      let k : Fin m :=
        Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) (Fin.natAdd r j)
      let uPlus : Fin m → ℝ := Function.update uStar k (uStar k + 1)
      let uMinus : Fin m → ℝ := Function.update uStar k (uStar k - 1)
      have huPlus : uPlus ∈ P.lagrangeMultiplierSet := by
        intro i
        -- The update index lies in the equality block, so every inequality multiplier is unchanged.
        have hne :
            Fin.castLE P.inequalityCount_le_constraintCount i ≠ k := by
          intro hEq
          have hval := congr_arg Fin.val hEq
          have hi_lt :
              (Fin.castLE P.inequalityCount_le_constraintCount i : Fin m).val < r := by
            simpa using i.isLt
          have hr_le : r ≤ (k : Fin m).val := by
            simp [k]
          exact (Nat.not_lt_of_ge hr_le) (hval ▸ hi_lt)
        simpa [BookOrdinaryConvexProgram.inequalityMultipliers, uPlus, Function.update, hne] using
          huStar_nonneg i
      have huMinus : uMinus ∈ P.lagrangeMultiplierSet := by
        intro i
        have hne :
            Fin.castLE P.inequalityCount_le_constraintCount i ≠ k := by
          intro hEq
          have hval := congr_arg Fin.val hEq
          have hi_lt :
              (Fin.castLE P.inequalityCount_le_constraintCount i : Fin m).val < r := by
            simpa using i.isLt
          have hr_le : r ≤ (k : Fin m).val := by
            simp [k]
          exact (Nat.not_lt_of_ge hr_le) (hval ▸ hi_lt)
        simpa [BookOrdinaryConvexProgram.inequalityMultipliers, uMinus, Function.update, hne] using
          huStar_nonneg i
      have hlePlus : P.lagrangianAtCoordinates uPlus x ≤ P.lagrangianAtCoordinates uStar x := hmax uPlus
      have hleMinus : P.lagrangianAtCoordinates uMinus x ≤ P.lagrangianAtCoordinates uStar x := hmax uMinus
      have hLPlus :
          P.lagrangianAtCoordinates uPlus x = (P.kuhnTuckerObjective uPlus x : EReal) := by
        exact coordinateLagrangian_coe P uPlus hxC huPlus
      have hLMinus :
          P.lagrangianAtCoordinates uMinus x = (P.kuhnTuckerObjective uMinus x : EReal) := by
        exact coordinateLagrangian_coe P uMinus hxC huMinus
      have hLStar :
          P.lagrangianAtCoordinates uStar x = (P.kuhnTuckerObjective uStar x : EReal) := by
        exact coordinateLagrangian_coe P uStar hxC huStar
      have hreal_le_plus :
          P.kuhnTuckerObjective uPlus x ≤ P.kuhnTuckerObjective uStar x :=
        by
          have hle' :
              (P.kuhnTuckerObjective uPlus x : EReal) ≤ (P.kuhnTuckerObjective uStar x : EReal) := by
            simpa [hLPlus, hLStar] using hlePlus
          exact EReal.coe_le_coe_iff.1 hle'
      have hreal_le_minus :
          P.kuhnTuckerObjective uMinus x ≤ P.kuhnTuckerObjective uStar x :=
        by
          have hle' :
              (P.kuhnTuckerObjective uMinus x : EReal) ≤ (P.kuhnTuckerObjective uStar x : EReal) := by
            simpa [hLMinus, hLStar] using hleMinus
          exact EReal.coe_le_coe_iff.1 hle'
      -- Use update formulas to deduce both `f_j(x) ≤ 0` and `f_j(x) ≥ 0`.
      have hupdatePlus :=
        kuhnTuckerObjective_update_equality
          P uStar j (uStar k + 1) x
      have hupdateMinus :=
        kuhnTuckerObjective_update_equality
          P uStar j (uStar k - 1) x
      have hle0 : P.equalityConstraint j x ≤ 0 := by
        -- From `kuhnTuckerObjective(uStar with +1) ≤ kuhnTuckerObjective(uStar)`.
        have : (uStar k + 1 - P.equalityMultipliers uStar j) * P.equalityConstraint j x ≤ 0 := by
          have : P.kuhnTuckerObjective uStar x +
              (uStar k + 1 - P.equalityMultipliers uStar j) * P.equalityConstraint j x ≤
                P.kuhnTuckerObjective uStar x := by
            have : P.kuhnTuckerObjective uPlus x =
                P.kuhnTuckerObjective uStar x +
                  (uStar k + 1 - P.equalityMultipliers uStar j) * P.equalityConstraint j x := by
              simpa [uPlus, k] using hupdatePlus
            simpa [this] using hreal_le_plus
          linarith
        -- The scalar coefficient is `1` since `P.equalityMultipliers uStar j = uStar k`.
        have hmult : P.equalityMultipliers uStar j = uStar k := by rfl
        simpa [hmult] using this
      have hge0 : 0 ≤ P.equalityConstraint j x := by
        -- Apply the same argument to the `-1` update to get `-f_j(x) ≤ 0`.
        have : (uStar k - 1 - P.equalityMultipliers uStar j) * P.equalityConstraint j x ≤ 0 := by
          have : P.kuhnTuckerObjective uStar x +
              (uStar k - 1 - P.equalityMultipliers uStar j) * P.equalityConstraint j x ≤
                P.kuhnTuckerObjective uStar x := by
            have : P.kuhnTuckerObjective uMinus x =
                P.kuhnTuckerObjective uStar x +
                  (uStar k - 1 - P.equalityMultipliers uStar j) * P.equalityConstraint j x := by
              simpa [uMinus, k] using hupdateMinus
            simpa [this] using hreal_le_minus
          linarith
        have hmult : P.equalityMultipliers uStar j = uStar k := by rfl
        -- The coefficient now is `-1`, so the inequality becomes `0 ≤ f_j(x)`.
        have : (-1 : ℝ) * P.equalityConstraint j x ≤ 0 := by simpa [hmult] using this
        linarith
      exact le_antisymm hle0 hge0
    -- Complementary slackness comes from comparing with the update that sets a multiplier to `0`.
    have hcomp :
        ∀ i : Fin r,
          P.inequalityMultipliers uStar i * P.inequalityConstraint i x = 0 := by
      intro i
      let j : Fin m := Fin.castLE P.inequalityCount_le_constraintCount i
      let uZero : Fin m → ℝ := Function.update uStar j 0
      have huZero : uZero ∈ P.lagrangeMultiplierSet := by
        intro k
        by_cases hk : k = i
        · -- Use `hk` only to rewrite the goal; then `simp` sees the updated coordinate.
          simpa [hk, BookOrdinaryConvexProgram.inequalityMultipliers, uZero, j, Function.update]
        · have hne :
              Fin.castLE P.inequalityCount_le_constraintCount k ≠ j := by
            intro hEq
            exact hk ((Fin.castLE_inj).1 hEq)
          -- All other components agree with `uStar`.
          simpa [BookOrdinaryConvexProgram.inequalityMultipliers, uZero, Function.update, hne] using
            huStar_nonneg k
      have hle : P.lagrangianAtCoordinates uZero x ≤ P.lagrangianAtCoordinates uStar x := hmax uZero
      have hLZero :
          P.lagrangianAtCoordinates uZero x = (P.kuhnTuckerObjective uZero x : EReal) := by
        exact coordinateLagrangian_coe P uZero hxC huZero
      have hLStar :
          P.lagrangianAtCoordinates uStar x = (P.kuhnTuckerObjective uStar x : EReal) := by
        exact coordinateLagrangian_coe P uStar hxC huStar
      have hreal_le :
          P.kuhnTuckerObjective uZero x ≤ P.kuhnTuckerObjective uStar x :=
        by
          have hle' :
              (P.kuhnTuckerObjective uZero x : EReal) ≤ (P.kuhnTuckerObjective uStar x : EReal) := by
            simpa [hLZero, hLStar] using hle
          exact EReal.coe_le_coe_iff.1 hle'
      have hupdate :=
        kuhnTuckerObjective_update_inequality
          P uStar i 0 x
      have hmult : P.inequalityMultipliers uStar i = uStar j := by rfl
      -- The update identity gives `kuhnTuckerObjective uZero x = kuhnTuckerObjective uStar x - λ_i f_i(x)`.
      have hle0 : 0 ≤ P.inequalityMultipliers uStar i * P.inequalityConstraint i x := by
        have : P.kuhnTuckerObjective uStar x +
            (0 - P.inequalityMultipliers uStar i) * P.inequalityConstraint i x ≤
              P.kuhnTuckerObjective uStar x := by
          have : P.kuhnTuckerObjective uZero x =
              P.kuhnTuckerObjective uStar x +
                (0 - P.inequalityMultipliers uStar i) * P.inequalityConstraint i x := by
            simpa [uZero, j] using hupdate
          simpa [this] using hreal_le
        -- This inequality is exactly `-(λ_i f_i(x)) ≤ 0`.
        have : (-P.inequalityMultipliers uStar i) * P.inequalityConstraint i x ≤ 0 := by
          have htmp :
              (0 - P.inequalityMultipliers uStar i) * P.inequalityConstraint i x ≤ 0 := by
            linarith
          simpa using htmp
        linarith
      -- Combine with feasibility `f_i(x) ≤ 0` to conclude `λ_i f_i(x) = 0`.
      have hle : P.inequalityMultipliers uStar i * P.inequalityConstraint i x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (huStar_nonneg i) (hineq_feas i)
      exact le_antisymm hle hle0
    -- Stationarity follows from the primal minimization inequality rewritten for the extended objective.
    have hstationarity :
        (0 : Fin n → ℝ) ∈ P.kuhnTuckerStationaritySet uStar x := by
      -- Convert the primal inequality into a pointwise lower bound for the extended objective.
      have hlower :
          ∀ z : Fin n → ℝ, P.extendedKuhnTuckerObjective uStar x ≤ P.extendedKuhnTuckerObjective uStar z := by
        intro z
        have hz : P.lagrangianAtCoordinates uStar x ≤ P.lagrangianAtCoordinates uStar z := hmin z
        -- Rewrite both sides using the multiplier-set assumption `huStar`.
        simpa [BookOrdinaryConvexProgram.lagrangianAtCoordinates_eq_extendedObjective
          P uStar huStar x,
          BookOrdinaryConvexProgram.lagrangianAtCoordinates_eq_extendedObjective
          P uStar huStar z] using hz
      -- Apply the zero-subgradient characterization.
      exact
        (ERealFunction.zero_mem_coordinateSlopes_iff
          (f := P.extendedKuhnTuckerObjective uStar) (x := x)).2 hlower
    -- Assemble the point conditions.
    refine ⟨hxC, ?_, heq_feas, ?_⟩
    · intro i
      refine ⟨huStar_nonneg i, hineq_feas i, hcomp i⟩
    · simpa [BookOrdinaryConvexProgram.kuhnTuckerStationaritySet] using hstationarity
  · intro hconditions
    rcases hconditions with ⟨hxC, hineq, heq, hstationarity⟩
    -- Extract the multiplier-set membership from the nonnegativity block.
    have huStar : uStar ∈ P.lagrangeMultiplierSet := by
      intro i
      exact (hineq i).1
    -- The saddle-point inequalities split into maximization in `u` and minimization in `x`.
    constructor
    · intro u
      by_cases hu : u ∈ P.lagrangeMultiplierSet
      · -- Inside the multiplier set the Lagrangian value is a real coercion.
        have hL_u : P.lagrangianAtCoordinates u x = (P.kuhnTuckerObjective u x : EReal) := by
          exact coordinateLagrangian_coe P u hxC hu
        have hL_star : P.lagrangianAtCoordinates uStar x = (P.kuhnTuckerObjective uStar x : EReal) := by
          exact coordinateLagrangian_coe P uStar hxC huStar
        -- Show `kuhnTuckerObjective u x ≤ kuhnTuckerObjective uStar x` using feasibility and
        -- complementary slackness at `x`.
        have hxFeasible : x ∈ P.feasibleSet := by
          refine ⟨hxC, ?_, ?_⟩
          · intro i
            exact (hineq i).2.1
          · intro j
            exact heq j
        have hu_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers u i := by
          simpa [BookOrdinaryConvexProgram.lagrangeMultiplierSet] using hu
        have hkuhn_le_obj :
            P.kuhnTuckerObjective u x ≤ P.objective x :=
          kuhnTuckerObjective_le_of_feasible
            P u hxFeasible hu_nonneg
        -- Compute `kuhnTuckerObjective uStar x = objective x` from complementary slackness and `heq`.
        have hkuhn_star_eq_obj : P.kuhnTuckerObjective uStar x = P.objective x := by
          -- The inequality part is a sum of the complementary-slackness products.
          have hsum_ineq_zero :
              ∑ i : Fin r, P.inequalityMultipliers uStar i * P.inequalityConstraint i x = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i hi
            simpa using (hineq i).2.2
          have hsum_eq_zero :
              ∑ j : Fin (m - r), P.equalityMultipliers uStar j * P.equalityConstraint j x = 0 := by
            refine Finset.sum_eq_zero ?_
            intro j hj
            simp [heq j]
          unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
          simp [hsum_ineq_zero, hsum_eq_zero]
        have hkuhn_le_star : P.kuhnTuckerObjective u x ≤ P.kuhnTuckerObjective uStar x := by
          calc
            P.kuhnTuckerObjective u x ≤ P.objective x := hkuhn_le_obj
            _ = P.kuhnTuckerObjective uStar x := hkuhn_star_eq_obj.symm
        have hereal :
            (P.kuhnTuckerObjective u x : EReal) ≤ (P.kuhnTuckerObjective uStar x : EReal) :=
          EReal.coe_le_coe_iff.2 hkuhn_le_star
        simpa [hL_u, hL_star] using hereal
      · -- Outside the multiplier set, the Lagrangian is `⊥` at points in `C`.
        have hL_u : P.lagrangianAtCoordinates u x = (⊥ : EReal) := by
          exact coordinateLagrangian_bot P u hxC hu
        -- Since `⊥ ≤ _` always holds, this case is immediate.
        simpa [hL_u]
    · intro z
      -- Turn the stationarity condition into a pointwise lower bound for the extended objective.
      have hlower :
          ∀ y : Fin n → ℝ,
            P.extendedKuhnTuckerObjective uStar x ≤ P.extendedKuhnTuckerObjective uStar y :=
        (ERealFunction.zero_mem_coordinateSlopes_iff
          (f := P.extendedKuhnTuckerObjective uStar) (x := x)).1 hstationarity
      have hz := hlower z
      -- Rewrite back to the Lagrangian using the multiplier-set assumption `huStar`.
      change P.lagrangianAtCoordinates uStar x ≤ P.lagrangianAtCoordinates uStar z
      simpa
        [BookOrdinaryConvexProgram.lagrangianAtCoordinates_eq_extendedObjective
          P uStar huStar x,
          BookOrdinaryConvexProgram.lagrangianAtCoordinates_eq_extendedObjective
          P uStar huStar z] using hz

/-- On a nonempty ambient set, a Kuhn–Tucker multiplier and a primal optimum
form a Lagrangian saddle point, and every saddle point gives such a pair. -/
theorem kuhnTucker_optimal_iff_saddle
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hconstraint_nonempty : P.constraintSet.Nonempty)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    (P.IsKuhnTuckerVector uStar ∧ P.IsOptimalSolution x) ↔
      P.IsLagrangianSaddlePoint uStar x := by
  constructor
  · rintro ⟨hKT, hxOpt⟩
    -- From optimality, the point is feasible, hence lies in the constraint set.
    have hxC : x ∈ P.constraintSet := hxOpt.1.1
    -- The Kuhn--Tucker definition implies nonnegativity of the inequality multipliers.
    have huStar : uStar ∈ P.lagrangeMultiplierSet := by
      simpa [BookOrdinaryConvexProgram.lagrangeMultiplierSet] using hKT.1
    -- Theorem 6.28.1 already shows `h(uStar, x) = f₀(x)` at an optimal solution.
    have hkuhn_star_eq_obj : P.kuhnTuckerObjective uStar x = P.objective x :=
      kuhnTuckerObjective_eq_of_isOptimalSolution P uStar hxOpt hKT
    -- First prove the maximization inequality in the multiplier variable.
    have hmax : ∀ u : Fin m → ℝ, P.lagrangianAtCoordinates u x ≤ P.lagrangianAtCoordinates uStar x := by
      intro u
      by_cases hu : u ∈ P.lagrangeMultiplierSet
      · have hL_u : P.lagrangianAtCoordinates u x = (P.kuhnTuckerObjective u x : EReal) := by
          exact coordinateLagrangian_coe P u hxC hu
        have hL_star : P.lagrangianAtCoordinates uStar x = (P.kuhnTuckerObjective uStar x : EReal) := by
          exact coordinateLagrangian_coe P uStar hxC huStar
        have hxFeasible : x ∈ P.feasibleSet := hxOpt.1
        have hu_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers u i := by
          simpa [BookOrdinaryConvexProgram.lagrangeMultiplierSet] using hu
        have hkuhn_le_obj :
            P.kuhnTuckerObjective u x ≤ P.objective x :=
          kuhnTuckerObjective_le_of_feasible
            P u hxFeasible hu_nonneg
        have hkuhn_le_star : P.kuhnTuckerObjective u x ≤ P.kuhnTuckerObjective uStar x := by
          calc
            P.kuhnTuckerObjective u x ≤ P.objective x := hkuhn_le_obj
            _ = P.kuhnTuckerObjective uStar x := hkuhn_star_eq_obj.symm
        have hereal :
            (P.kuhnTuckerObjective u x : EReal) ≤ (P.kuhnTuckerObjective uStar x : EReal) :=
          EReal.coe_le_coe_iff.2 hkuhn_le_star
        simpa [hL_u, hL_star] using hereal
      · -- Outside the multiplier set the Lagrangian is `⊥` at feasible points.
        have hL_u : P.lagrangianAtCoordinates u x = (⊥ : EReal) := by
          exact coordinateLagrangian_bot P u hxC hu
        simpa [hL_u]
    -- Next prove the minimization inequality in the primal variable.
    have hmin : ∀ z : Fin n → ℝ, P.lagrangianAtCoordinates uStar x ≤ P.lagrangianAtCoordinates uStar z := by
      intro z
      by_cases hzC : z ∈ P.constraintSet
      · rcases hKT with ⟨_, v, hvInf, hvOpt⟩
        have hoptVal : P.optimalValue = ((P.objective x : ℝ) : EReal) :=
          (P.objective_eq_optimalValue_of_isOptimalSolution hxOpt).symm
        have hvx : (P.kuhnTuckerObjective uStar x : EReal) = (v : EReal) := by
          calc
            (P.kuhnTuckerObjective uStar x : EReal) = ((P.objective x : ℝ) : EReal) := by
              simpa [hkuhn_star_eq_obj]
            _ = P.optimalValue := hoptVal.symm
            _ = (v : EReal) := hvOpt
        have hvle :
            (v : EReal) ≤ ((P.kuhnTuckerObjective uStar z : ℝ) : EReal) := by
          -- `z ∈ C` gives a witness for `sInf_le`.
          rw [← hvInf]
          exact sInf_le ⟨z, hzC, rfl⟩
        have hkuhn_le :
            (P.kuhnTuckerObjective uStar x : EReal) ≤ (P.kuhnTuckerObjective uStar z : EReal) := by
          -- Use the `v` identification from the Kuhn--Tucker hypothesis.
          calc
            (P.kuhnTuckerObjective uStar x : EReal) = (v : EReal) := hvx
            _ ≤ ((P.kuhnTuckerObjective uStar z : ℝ) : EReal) := hvle
        have hL_star_x : P.lagrangianAtCoordinates uStar x = (P.kuhnTuckerObjective uStar x : EReal) := by
          exact coordinateLagrangian_coe P uStar hxC huStar
        have hL_star_z : P.lagrangianAtCoordinates uStar z = (P.kuhnTuckerObjective uStar z : EReal) := by
          exact coordinateLagrangian_coe P uStar hzC huStar
        simpa [hL_star_x, hL_star_z] using hkuhn_le
      · -- Outside `C`, the Lagrangian is `⊤`, so the inequality is automatic.
        have hLz : P.lagrangianAtCoordinates uStar z = (⊤ : EReal) :=
          coordinateLagrangian_top P uStar hzC
        simpa [hLz]
    exact ⟨hmax, hmin⟩
  · intro hsaddle
    -- Convert the saddle-point condition into explicit KKT conditions, then recover optimality and
    -- the Kuhn--Tucker vector certificate from those inequalities.
    have hconditions :
        P.SatisfiesKuhnTuckerPointConditions uStar x :=
      (isLagrangianSaddlePoint_iff_pointConditions
        P hconstraint_nonempty uStar x).1 hsaddle
    rcases hconditions with ⟨hxC, hineq, heq, _hstationarity⟩
    -- Feasibility is immediate from the explicit constraint conditions.
    have hxFeasible : x ∈ P.feasibleSet := by
      refine ⟨hxC, ?_, ?_⟩
      · intro i
        exact (hineq i).2.1
      · intro j
        exact heq j
    -- Prove optimality by chaining saddle inequalities against any feasible point.
    have huStar : uStar ∈ P.lagrangeMultiplierSet := by
      intro i
      exact (hineq i).1
    have hkuhn_star_eq_obj : P.kuhnTuckerObjective uStar x = P.objective x := by
      have hsum_ineq_zero :
          ∑ i : Fin r, P.inequalityMultipliers uStar i * P.inequalityConstraint i x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        simpa using (hineq i).2.2
      have hsum_eq_zero :
          ∑ j : Fin (m - r), P.equalityMultipliers uStar j * P.equalityConstraint j x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        simp [heq j]
      unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
      simp [hsum_ineq_zero, hsum_eq_zero]
    have hL_star_x : P.lagrangianAtCoordinates uStar x = ((P.objective x : ℝ) : EReal) := by
      have : P.lagrangianAtCoordinates uStar x = (P.kuhnTuckerObjective uStar x : EReal) := by
        exact coordinateLagrangian_coe P uStar hxC huStar
      simpa [this, hkuhn_star_eq_obj]
    have hxOptimal : ∀ y ∈ P.feasibleSet, P.objective x ≤ P.objective y := by
      intro y hyFeasible
      have hyC : y ∈ P.constraintSet := hyFeasible.1
      have hLag_le : P.lagrangianAtCoordinates uStar x ≤ P.lagrangianAtCoordinates uStar y := hsaddle.2 y
      have hLy : P.lagrangianAtCoordinates uStar y = (P.kuhnTuckerObjective uStar y : EReal) := by
        exact coordinateLagrangian_coe P uStar hyC huStar
      have hkuhn_le_obj :
          P.kuhnTuckerObjective uStar y ≤ P.objective y :=
        kuhnTuckerObjective_le_of_feasible
          P uStar hyFeasible (fun i => (hineq i).1)
      -- Rewrite the saddle inequality as a real inequality.
      have : ((P.objective x : ℝ) : EReal) ≤ ((P.objective y : ℝ) : EReal) := by
        calc
          ((P.objective x : ℝ) : EReal) = P.lagrangianAtCoordinates uStar x := hL_star_x.symm
          _ ≤ P.lagrangianAtCoordinates uStar y := hLag_le
          _ = (P.kuhnTuckerObjective uStar y : EReal) := hLy
          _ ≤ ((P.objective y : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hkuhn_le_obj
      exact EReal.coe_le_coe_iff.1 this
    have hxOpt : P.IsOptimalSolution x := ⟨hxFeasible, hxOptimal⟩
    -- Now package the Kuhn--Tucker certificate using the saddle inequalities as the infimum data.
    have hKT_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers uStar i := fun i => (hineq i).1
    have hoptVal : P.optimalValue = ((P.objective x : ℝ) : EReal) :=
      (P.objective_eq_optimalValue_of_isOptimalSolution hxOpt).symm
    have hsInf_eq :
        sInf ((fun z => ((P.kuhnTuckerObjective uStar z : ℝ) : EReal)) '' P.constraintSet) =
          ((P.objective x : ℝ) : EReal) := by
      -- The saddle-point inequality gives `objective x` as a lower bound on the image set.
      have hlower :
          ((P.objective x : ℝ) : EReal) ≤
            sInf ((fun z => ((P.kuhnTuckerObjective uStar z : ℝ) : EReal)) '' P.constraintSet) := by
        refine le_sInf ?_
        rintro _ ⟨z, hzC, rfl⟩
        have hzLag : P.lagrangianAtCoordinates uStar x ≤ P.lagrangianAtCoordinates uStar z := hsaddle.2 z
        have hLz : P.lagrangianAtCoordinates uStar z = (P.kuhnTuckerObjective uStar z : EReal) := by
          exact coordinateLagrangian_coe P uStar hzC huStar
        -- Rewrite `P.lagrangianAtCoordinates uStar x` to `objective x`.
        simpa [hL_star_x, hLz] using hzLag
      -- The infimum is also bounded above by the value at `x` since `x ∈ C`.
      have hupper :
          sInf ((fun z => ((P.kuhnTuckerObjective uStar z : ℝ) : EReal)) '' P.constraintSet) ≤
            ((P.objective x : ℝ) : EReal) := by
        have : sInf ((fun z => ((P.kuhnTuckerObjective uStar z : ℝ) : EReal)) '' P.constraintSet) ≤
            ((P.kuhnTuckerObjective uStar x : ℝ) : EReal) :=
          sInf_le ⟨x, hxC, rfl⟩
        -- Use `kuhnTuckerObjective uStar x = objective x`.
        simpa [hkuhn_star_eq_obj] using this
      exact le_antisymm hupper hlower
    -- Extract the real witness `v = objective x` and close the definition.
    refine ⟨⟨hKT_nonneg, P.objective x, ?_, ?_⟩, hxOpt⟩
    · -- Coerce the infimum equality back to a real number.
      simpa using hsInf_eq
    · -- And match the optimal value with the same real number.
      simpa using hoptVal

/-- On a nonempty ambient set, a Kuhn–Tucker multiplier and an optimal primal point
give a saddle point of the coordinate Lagrangian. The saddle point condition is in turn
equivalent to ambient membership, primal feasibility, multiplier nonnegativity,
complementary slackness, and zero subgradient of the indicator-extended weighted
objective. A zero multiplier contributes zero to the weighted objective.

If the ambient set is empty, the coordinate Lagrangian is constantly `⊤` and every
pair is a saddle point. -/
theorem saddle_characterization
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hconstraint_nonempty : P.constraintSet.Nonempty)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    ((P.IsKuhnTuckerVector uStar ∧ P.IsOptimalSolution x) ↔
      P.IsLagrangianSaddlePoint uStar x) ∧
      (P.IsLagrangianSaddlePoint uStar x ↔
        P.SatisfiesKuhnTuckerPointConditions uStar x) :=
  ⟨P.kuhnTucker_optimal_iff_saddle hconstraint_nonempty uStar x,
    P.isLagrangianSaddlePoint_iff_pointConditions hconstraint_nonempty uStar x⟩

end BookOrdinaryConvexProgram
