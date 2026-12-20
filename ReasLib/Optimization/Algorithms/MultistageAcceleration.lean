/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs

/-!
# Multistage acceleration for strongly convex optimization

The outer iteration starts each inner run at the preceding stage output and
runs it for `⌈kₚ / 2^(k / (2p))⌉` iterations at stage `k`. Summing the stage
lengths gives the total number of inner iterations. The stopping stage is the
first outer iterate in the prescribed terminal region, including stage zero
when the starting point already belongs to that region.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 5
-/

public section

noncomputable section

universe u

variable {E : Type u}

namespace MultistageAcceleration

/-- The stage length `t_{k+1}` used at zero-based outer stage `k` in the multistage acceleration
schedule, namely `⌈k_p / 2^{k / (2p)}⌉`. -/
@[expose] def stageLength
    (kp : ℕ) (p : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil ((kp : ℝ) / Real.rpow (2 : ℝ) ((k : ℝ) / (2 * p)))

end MultistageAcceleration

-- Proof sketch: if `kp ≥ 1`, then the real-valued stage-length expression is strictly positive,
-- so its ceiling is at least `1`.
/-- Positive threshold indices produce positive stage lengths throughout the multistage schedule. -/
theorem one_le_stronglyConvexMultiStageAccelerationStageLength
    {kp : ℕ} (hkp : 1 ≤ kp) (p : ℝ) (k : ℕ) :
    1 ≤ MultistageAcceleration.stageLength kp p k := by
  change 1 ≤ Nat.ceil ((kp : ℝ) / Real.rpow (2 : ℝ) ((k : ℝ) / (2 * p)))
  rw [Nat.one_le_ceil_iff]
  have hkp' : (0 : ℝ) < kp := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hkp
  have hrpow : 0 < Real.rpow (2 : ℝ) ((k : ℝ) / (2 * p)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  exact div_pos hkp' hrpow

/-- The total number of lower-level iterations performed during the first `T` stages of the
multistage strategy. -/
@[expose] def stronglyConvexMultiStageAccelerationTotalLowerLevelIterations
    (kp : ℕ) (p : ℝ) (T : ℕ) : ℕ :=
  Finset.sum (Finset.range T) fun k ↦ MultistageAcceleration.stageLength kp p k

namespace MultistageAcceleration

/-- The outer-stage orbit `(y_k)` of the multistage strategy, started at `x₀` and
updated by running the inner method for the scheduled stage length
`⌈k_p / 2^{k / (2p)}⌉` at each stage. -/
@[expose] def orbit
    (innerIterate : ℕ → E → E) (kp : ℕ) (p : ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      innerIterate (stageLength kp p k) (orbit innerIterate kp p x0 k)

/-- The multistage outer orbit starts at the prescribed point `x₀`. -/
@[simp] theorem orbit_zero
    (innerIterate : ℕ → E → E) (kp : ℕ) (p : ℝ) (x0 : E) :
    orbit innerIterate kp p x0 0 = x0 :=
  rfl

/-- The successor stage output is obtained by applying the prescribed
`⌈k_p / 2^{k / (2p)}⌉`-step inner run to the previous stage output. -/
@[simp] theorem orbit_succ
    (innerIterate : ℕ → E → E) (kp : ℕ) (p : ℝ) (x0 : E) (k : ℕ) :
    orbit innerIterate kp p x0 (k + 1) =
      innerIterate (stageLength kp p k) (orbit innerIterate kp p x0 k) :=
  rfl

end MultistageAcceleration

/-- The stopping stage `T` is the least outer-stage index whose output lies in the terminal
region `Q_f`. Stage zero qualifies when the initial point belongs to `Q_f`. -/
@[expose] def IsStronglyConvexMultiStageAccelerationStoppingStage
    (innerIterate : ℕ → E → E) (Qf : Set E) (kp : ℕ) (p : ℝ) (x0 : E) (T : ℕ) : Prop :=
  IsLeast {n : ℕ | MultistageAcceleration.orbit innerIterate kp p x0 n ∈ Qf} T

/-- An index `T` is a stopping stage exactly when the outer orbit belongs to `Q_f` at `T`
and lies outside `Q_f` at every earlier stage. -/
@[simp] theorem MultistageAcceleration.isStoppingStage_iff
    (innerIterate : ℕ → E → E) (Qf : Set E) (kp : ℕ) (p : ℝ) (x0 : E) (T : ℕ) :
    IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T ↔
      MultistageAcceleration.orbit innerIterate kp p x0 T ∈ Qf ∧
        ∀ m : ℕ, m < T → MultistageAcceleration.orbit innerIterate kp p x0 m ∉ Qf := by
  change
    IsLeast
      {n : ℕ | MultistageAcceleration.orbit innerIterate kp p x0 n ∈ Qf}
      T ↔
        MultistageAcceleration.orbit innerIterate kp p x0 T ∈ Qf ∧
          ∀ m : ℕ, m < T → MultistageAcceleration.orbit innerIterate kp p x0 m ∉ Qf
  constructor
  · rintro ⟨hT, hleast⟩
    refine ⟨hT, fun m hm hmQf ↦ ?_⟩
    exact (not_le_of_gt hm) (hleast hmQf)
  · rintro ⟨hT, hlt⟩
    refine ⟨hT, fun m hm ↦ le_of_not_gt fun hmT ↦ ?_⟩
    exact hlt m hmT hm

/-- The stopping-stage output lies in the terminal region `Q_f`. -/
theorem IsStronglyConvexMultiStageAccelerationStoppingStage.mem
    {innerIterate : ℕ → E → E} {Qf : Set E} {kp : ℕ} {p : ℝ} {x0 : E} {T : ℕ}
    (hT : IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T) :
    MultistageAcceleration.orbit innerIterate kp p x0 T ∈ Qf :=
  hT.1

section

variable {innerIterate : ℕ → E → E} {Qf : Set E} {kp T k : ℕ} {p : ℝ} {x0 : E}

/-- Every stage strictly before a stopping stage lies outside the terminal region `Q_f`. -/
theorem stronglyConvexMultiStageAcceleration_not_mem_of_lt_stoppingStage
    (hT : IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T)
    (hk : k < T) :
    MultistageAcceleration.orbit innerIterate kp p x0 k ∉ Qf := by
  intro hkQf
  exact Nat.not_le_of_lt hk <| hT.2 hkQf

/-- If the initial point lies outside `Q_f`, then every stopping stage is positive. -/
theorem IsStronglyConvexMultiStageAccelerationStoppingStage.one_le_of_initial_not_mem
    (hT : IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T)
    (hx0 : x0 ∉ Qf) :
    1 ≤ T := by
  refine Nat.succ_le_of_lt <| Nat.pos_of_ne_zero fun hzero ↦ ?_
  have hmem : MultistageAcceleration.orbit innerIterate kp p x0 0 ∈ Qf := by
    simpa [hzero] using IsStronglyConvexMultiStageAccelerationStoppingStage.mem hT
  exact hx0 <| by simpa using hmem

end
