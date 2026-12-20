/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.FlowCover
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-step lifting for a single flow variable

The one-step flow set pairs a binary selector with a nonnegative flow bounded
by the capacity times the selector. If the lifting profile is nonnegative
at zero, validity of a lifted affine expression reduces to the minorant
condition on the interval from zero to the capacity. The module also
characterizes two distinct contacts, including for the positive-part profile,
and handles a residual flow cap by taking the smaller of the capacity and the
cap.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3.
-/

public section

open Set

/-- The single-node flow set with one coordinate, capacity `a_i`, and total flow bounded
by `max a_i 0`. -/
@[expose] def one_step_flow_set (a_i : ℝ) : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  single_node_flow_set (fun _ ↦ a_i) (max a_i 0)

/-- A pair `(x, y)` belongs to the one-coordinate flow set exactly when `x 0` is binary
and `0 ≤ y 0 ≤ a_i * x 0`. -/
theorem mem_one_step_flow_set_iff
    {a_i : ℝ} {p : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    p ∈ one_step_flow_set a_i ↔
      (p.1 0 = 0 ∨ p.1 0 = 1) ∧
        0 ≤ p.2 0 ∧
          p.2 0 ≤ a_i * p.1 0 := by
  constructor
  · intro hp
    rcases (mem_single_node_flow_set_iff (fun _ ↦ a_i) (max a_i 0) p).mp hp with
      ⟨hx, hy_nonneg, _, hy_le⟩
    simpa using ⟨hx 0, hy_nonneg 0, hy_le 0⟩
  · rintro ⟨hx, hy_nonneg, hy_le⟩
    refine (mem_single_node_flow_set_iff (fun _ ↦ a_i) (max a_i 0) p).mpr ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      simpa using hx
    · intro j
      fin_cases j
      simpa using hy_nonneg
    · rcases hx with hx | hx
      · rw [hx] at hy_le
        have hy_le_zero : p.2 0 ≤ 0 := by
          simpa using hy_le
        have hzero : p.2 0 = 0 := le_antisymm hy_le_zero hy_nonneg
        simp [hzero]
      · rw [hx] at hy_le
        have hy_le_ai : p.2 0 ≤ a_i := by
          simpa using hy_le
        simpa using hy_le_ai.trans (le_max_left a_i 0)
    · intro j
      fin_cases j
      simpa using hy_le

/-- The pair with both coordinates zero belongs to the one-step flow set at any capacity. -/
lemma zero_mem_one_step_flow_set (a_i : ℝ) :
    ((fun _ : Fin 1 ↦ (0 : ℝ)), fun _ : Fin 1 ↦ (0 : ℝ)) ∈ one_step_flow_set a_i := by
  -- The zero pair satisfies each coordinate condition in the one-step membership criterion.
  rw [mem_one_step_flow_set_iff]
  refine ⟨Or.inl rfl, le_rfl, ?_⟩
  simp

/-- The lifting inequality `α_i * y 0 + β_i * x 0 ≤ f_i (y 0)` holds for every
feasible pair `(x, y)` in the one-coordinate flow set of capacity `a_i`. -/
@[expose] def one_step_lifting_valid
    (a_i : ℝ) (f_i : ℝ → ℝ) (α_i β_i : ℝ) : Prop :=
  ∀ ⦃p : (Fin 1 → ℝ) × (Fin 1 → ℝ)⦄,
    p ∈ one_step_flow_set a_i →
      α_i * p.2 0 + β_i * p.1 0 ≤ f_i (p.2 0)

/-- Validity of the one-step lifting inequality is equivalent to the pointwise bound
`α_i * y 0 + β_i * x 0 ≤ f_i (y 0)` on the one-coordinate flow set. -/
theorem one_step_lifting_valid_iff
    {a_i : ℝ} {f_i : ℝ → ℝ} {α_i β_i : ℝ} :
    one_step_lifting_valid a_i f_i α_i β_i ↔
      ∀ ⦃p : (Fin 1 → ℝ) × (Fin 1 → ℝ)⦄,
        p ∈ one_step_flow_set a_i →
          α_i * p.2 0 + β_i * p.1 0 ≤ f_i (p.2 0) :=
  Iff.rfl

/-- A tight point is a scalar `y_i` in `[0, a_i]` at which the affine expression
`α_i * y_i + β_i` equals `f_i y_i`. -/
@[expose] def one_step_lifting_tight_point
    (a_i : ℝ) (f_i : ℝ → ℝ) (α_i β_i : ℝ) (y_i : ℝ) : Prop :=
  y_i ∈ Icc (0 : ℝ) a_i ∧ α_i * y_i + β_i = f_i y_i

/-- If `f_i 0` is nonnegative, the one-step lifting inequality is valid exactly when
`α_i * y_i + β_i ≤ f_i y_i` holds for every `y_i ∈ [0, a_i]`. -/
theorem one_step_lifting_valid_iff_interval
    {a_i : ℝ} {f_i : ℝ → ℝ} {α_i β_i : ℝ}
    (hf_i_zero_nonneg : 0 ≤ f_i 0) :
    one_step_lifting_valid a_i f_i α_i β_i ↔
      ∀ y_i ∈ Icc (0 : ℝ) a_i, α_i * y_i + β_i ≤ f_i y_i := by
  constructor
  · intro hvalid y_i hy_i
    let p : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, fun _ ↦ y_i)
    have hp : p ∈ one_step_flow_set a_i := by
      rw [mem_one_step_flow_set_iff]
      change ((1 : ℝ) = 0 ∨ (1 : ℝ) = 1) ∧ 0 ≤ y_i ∧ y_i ≤ a_i * 1
      refine ⟨Or.inr rfl, hy_i.1, ?_⟩
      simpa using hy_i.2
    simpa [p] using hvalid hp
  · intro hinterval p hp
    rcases (mem_one_step_flow_set_iff.mp hp) with ⟨hx, hy_nonneg, hy_le⟩
    rcases hx with hx | hx
    · rw [hx] at hy_le
      have hy_le_zero : p.2 0 ≤ 0 := by
        simpa using hy_le
      have hy_zero : p.2 0 = 0 := le_antisymm hy_le_zero hy_nonneg
      rw [hx, hy_zero]
      simpa using hf_i_zero_nonneg
    · rw [hx] at hy_le
      rw [hx]
      simpa using hinterval (p.2 0) ⟨hy_nonneg, by simpa using hy_le⟩

/-- Two distinct tight points exist exactly when the affine expression `α_i * y + β_i`
agrees with `f_i y` at two distinct points of `[0, a_i]`. -/
theorem one_step_lifting_two_distinct_tight_points_iff
    {a_i : ℝ} {f_i : ℝ → ℝ} {α_i β_i : ℝ} :
    (∃ y_i' y_i'',
        y_i' ≠ y_i'' ∧
          one_step_lifting_tight_point a_i f_i α_i β_i y_i' ∧
            one_step_lifting_tight_point a_i f_i α_i β_i y_i'') ↔
      ∃ y_i' ∈ Icc (0 : ℝ) a_i,
        ∃ y_i'' ∈ Icc (0 : ℝ) a_i,
          y_i' ≠ y_i'' ∧
            α_i * y_i' + β_i = f_i y_i' ∧
              α_i * y_i'' + β_i = f_i y_i'' := by
  constructor
  · rintro ⟨y_i', y_i'', hne, ⟨hy_i', hEq_i'⟩, ⟨hy_i'', hEq_i''⟩⟩
    exact ⟨y_i', hy_i', y_i'', hy_i'', hne, hEq_i', hEq_i''⟩
  · rintro ⟨y_i', hy_i', y_i'', hy_i'', hne, hEq_i', hEq_i''⟩
    exact ⟨y_i', y_i'', hne, ⟨hy_i', hEq_i'⟩, ⟨hy_i'', hEq_i''⟩⟩

/-- For nonnegative `lam`, the coefficient pair `(1, -lam)` is valid on the one-step flow set
against the positive-part profile `z ↦ max (z - lam) 0`. -/
theorem one_step_lifting_valid_positive_part
    {a_i lam : ℝ}
    (hlam_nonneg : 0 ≤ lam) :
    one_step_lifting_valid a_i (fun z ↦ max (z - lam) 0) 1 (-lam) := by
  -- On the active selector branch, use the one-step interval criterion.
  rw [one_step_lifting_valid_iff_interval
      (a_i := a_i)
      (f_i := fun z ↦ max (z - lam) 0)
      (α_i := 1)
      (β_i := -lam)]
  · intro y hy
    -- The affine function `y - lam` is pointwise bounded by its positive part.
    simpa [one_mul] using (le_max_left (y - lam) (0 : ℝ))
  · -- At the origin the profile value is `0` because `lam` is nonnegative.
    have hneg : 0 - lam ≤ 0 := by
      linarith
    simpa [max_eq_right hneg]

/-- If `0 ≤ lam < a_i`, the coefficient pair `(1, -lam)` has two distinct tight levels,
`lam` and `a_i`, for the profile `z ↦ max (z - lam) 0`. -/
theorem one_step_lifting_positive_part_distinct_tight_points
    {a_i lam : ℝ}
    (hlam_nonneg : 0 ≤ lam)
    (hlam_lt_ai : lam < a_i) :
    ∃ y' y'',
      y' ≠ y'' ∧
        one_step_lifting_tight_point a_i (fun z ↦ max (z - lam) 0) 1 (-lam) y' ∧
        one_step_lifting_tight_point a_i (fun z ↦ max (z - lam) 0) 1 (-lam) y'' := by
  -- Choose the explicit source values where the positive-part profile is exact.
  have hlam_mem : lam ∈ Set.Icc (0 : ℝ) a_i := ⟨hlam_nonneg, hlam_lt_ai.le⟩
  have hai_nonneg : 0 ≤ a_i := le_trans hlam_nonneg hlam_lt_ai.le
  have hai_mem : a_i ∈ Set.Icc (0 : ℝ) a_i := ⟨hai_nonneg, le_rfl⟩
  refine ⟨lam, a_i, by linarith, ⟨hlam_mem, by simp⟩, ⟨hai_mem, ?_⟩⟩
  -- At `y = a_i`, the positive-part formula is just the affine expression itself.
  change 1 * a_i + -lam = max (a_i - lam) 0
  rw [max_eq_left (sub_nonneg.mpr hlam_lt_ai.le)]
  ring

/-- When `0 ≤ lam ≤ a_i`, the selector-one point with flow `lam` belongs to the one-step
flow set of capacity `a_i`. -/
theorem one_mem_one_step_flow_set_of_mem_Icc
    {a_i lam : ℝ}
    (hlam_nonneg : 0 ≤ lam)
    (hlam_le_ai : lam ≤ a_i) :
    ((fun _ : Fin 1 ↦ (1 : ℝ)), fun _ : Fin 1 ↦ lam) ∈ one_step_flow_set a_i := by
  -- This is the `x_i = 1` branch of the one-step constraints with `y_i = lam`.
  rw [mem_one_step_flow_set_iff]
  refine ⟨Or.inr rfl, hlam_nonneg, ?_⟩
  simpa using hlam_le_ai

namespace OneStepLifting

/-- Capped one-step lifting criterion records validity and two distinct contacts on the effective
flow interval `[0, min aᵢ b]`. -/
@[expose] def cappedCriterion
    (b aᵢ : ℝ) (f : ℝ → ℝ) (αᵢ βᵢ : ℝ) : Prop :=
  (∀ y ∈ Set.Icc (0 : ℝ) (min aᵢ b), αᵢ * y + βᵢ ≤ f y) ∧
    ∃ y' ∈ Set.Icc (0 : ℝ) (min aᵢ b),
      ∃ y'' ∈ Set.Icc (0 : ℝ) (min aᵢ b),
        y' ≠ y'' ∧
          αᵢ * y' + βᵢ = f y' ∧
            αᵢ * y'' + βᵢ = f y''

/-- If `f 0 ≥ 0`, a capped affine minorant with two distinct contacts is equivalent to validity
and two distinct tight points on the one-step flow set of capacity `min aᵢ b`. -/
theorem cappedCriterion_iff
    (b aᵢ : ℝ) (f : ℝ → ℝ) (αᵢ βᵢ : ℝ)
    (hf_zero_nonneg : 0 ≤ f 0) :
    cappedCriterion b aᵢ f αᵢ βᵢ ↔
      one_step_lifting_valid (min aᵢ b) f αᵢ βᵢ ∧
        ∃ y' y'',
          y' ≠ y'' ∧
            one_step_lifting_tight_point (min aᵢ b) f αᵢ βᵢ y' ∧
              one_step_lifting_tight_point (min aᵢ b) f αᵢ βᵢ y'' := by
  constructor
  · intro hdata
    -- Translate the interval half and the two contact witnesses through the one-step interval laws.
    rcases hdata with ⟨hvalid, htight⟩
    refine ⟨(one_step_lifting_valid_iff_interval hf_zero_nonneg).2 hvalid, ?_⟩
    exact one_step_lifting_two_distinct_tight_points_iff.mpr htight
  · rintro ⟨hvalid, htight⟩
    -- Recover the capped interval formulation from the canonical one-step predicates.
    refine ⟨(one_step_lifting_valid_iff_interval hf_zero_nonneg).1 hvalid, ?_⟩
    exact one_step_lifting_two_distinct_tight_points_iff.mp htight

/-- Capped one-step data only depends on the lifting profile over the feasible residual interval. -/
theorem cappedCriterion_congr
    {b aᵢ : ℝ} {f g : ℝ → ℝ} {αᵢ βᵢ : ℝ}
    (hfg : Set.EqOn f g (Set.Icc (0 : ℝ) b)) :
    cappedCriterion b aᵢ f αᵢ βᵢ ↔
      cappedCriterion b aᵢ g αᵢ βᵢ := by
  constructor
  · rintro ⟨hvalid, y', hy', y'', hy'', hne, hy'Eq, hy''Eq⟩
    refine ⟨?_, y', hy', y'', hy'', hne, ?_, ?_⟩
    · intro y hy
      -- Every capped point lies in `[0,b]`, where the two profiles agree.
      rw [← hfg ⟨hy.1, hy.2.trans (min_le_right _ _)⟩]
      exact hvalid y hy
    · rw [← hfg ⟨hy'.1, hy'.2.trans (min_le_right _ _)⟩]
      exact hy'Eq
    · rw [← hfg ⟨hy''.1, hy''.2.trans (min_le_right _ _)⟩]
      exact hy''Eq
  · rintro ⟨hvalid, y', hy', y'', hy'', hne, hy'Eq, hy''Eq⟩
    refine ⟨?_, y', hy', y'', hy'', hne, ?_, ?_⟩
    · intro y hy
      -- Rewrite in the reverse direction on the same effective interval.
      rw [hfg ⟨hy.1, hy.2.trans (min_le_right _ _)⟩]
      exact hvalid y hy
    · rw [hfg ⟨hy'.1, hy'.2.trans (min_le_right _ _)⟩]
      exact hy'Eq
    · rw [hfg ⟨hy''.1, hy''.2.trans (min_le_right _ _)⟩]
      exact hy''Eq

end OneStepLifting
