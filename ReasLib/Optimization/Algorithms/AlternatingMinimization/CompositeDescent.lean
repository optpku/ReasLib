/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.PrefixState
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.CompositeDecomposition
import ReasLib.Data.EReal.FiniteSum

/-!
# Descent in composite alternating minimization

Starting in the effective domain of a smooth term plus a block-separable
penalty, each intermediate state of an exact cyclic sweep stays in that domain
and has objective value at most the starting value.

Successive composite sweeps therefore form an exact alternating-minimization
trajectory for the full objective. The trajectory remains bounded when the
real sublevel sets of that objective are bounded.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

public section

open scoped BigOperators

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

namespace AlternatingMinimization

/-- During a composite alternating-minimization sweep from a feasible iterate, every Gauss–Seidel
prefix remains in the effective domain of `f + separableSum g` and has objective value at most
that of the starting iterate. -/
theorem composite_step_prefix_mem_effective_domain_and_le
    {f : ((i : Fin p) → Ei i) → EReal}
    {g : (i : Fin p) → Ei i → EReal}
    {x : ℕ → (i : Fin p) → Ei i}
    {k : ℕ}
    (hxk : x k ∈ effective_domain (f + separableSum g))
    (hstepk : IsAlternatingMinimizationCompositeStep f g (x k) (x (k + 1))) :
    ∀ n ≤ p,
      alternating_minimization_prefix_state x k n ∈
          effective_domain (f + separableSum g) ∧
        (f + separableSum g) (alternating_minimization_prefix_state x k n) ≤
          (f + separableSum g) (x k) := by
  intro n hn
  induction n with
  | zero =>
      -- At stage `0`, the prefix state is exactly the current iterate.
      constructor
      · simpa using hxk
      · simp
  | succ n ihn =>
      have hn_lt : n < p := Nat.lt_of_succ_le hn
      let i : Fin p := ⟨n, hn_lt⟩
      have hold := ihn (Nat.le_of_lt hn_lt)
      rcases hold with ⟨hold_dom, hold_le⟩
      have hmodel : IsAlternatingMinimizationCompositeModel f g :=
        hstepk.toIsAlternatingMinimizationCompositeModel
      have hinactive_ne_bot :
          (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then x (k + 1) j else x k j)) ≠ ⊥ := by
        -- The frozen inactive penalty sum avoids `⊥` because every block penalty does.
        exact
          EReal.finset_sum_ne_bot
            (Finset.univ.erase i)
            (fun j ↦ g j (if j.1 < i.1 then x (k + 1) j else x k j))
            (fun j _ ↦ (hmodel.g_proper j).ne_bot _)
      have hactive_ne_bot :
          alternating_minimization_composite_block_objective
              f g (x k) (x (k + 1)) i (x k i) ≠
            ⊥ := by
        -- The displayed active term is finite below because both summands avoid `⊥`.
        simpa [alternating_minimization_composite_block_objective_apply] using
          (EReal.add_ne_bot_iff.2
            ⟨hmodel.f_ne_bot
                (alternating_minimization_partial_state (x k) (x (k + 1)) i (x k i)),
              (hmodel.g_proper i).ne_bot (x k i)⟩)
      have hinactive :
          (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then x (k + 1) j else x k j)) =
            (((∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then x (k + 1) j else x k j)).toReal :
                ℝ) :
              EReal) := by
        have hold_old_dom :
            alternating_minimization_partial_state (x k) (x (k + 1)) i (x k i) ∈
              effective_domain (f + separableSum g) := by
          rw [← alternating_minimization_prefix_state_old_eq_partial_state x k i]
          exact hold_dom
        -- The minimizer equivalence requires the frozen inactive penalty to be finite.
        refine
          inactive_penalty_eq_coe_toReal_of_block_effective_domain
            f g (x k) (x (k + 1)) i
            hinactive_ne_bot
            hactive_ne_bot
            hold_old_dom
      have hfull_min :
          IsMinOn
            (alternating_minimization_block_objective
              (f + separableSum g)
              (x k)
              (x (k + 1))
              i)
            Set.univ
            (x (k + 1) i) := by
        -- Rewrite the composite one-block minimizer statement into the full objective slice.
        exact
          (block_objective_minimizer_iff
            f g (x k) (x (k + 1)) i
            hinactive
            (x (k + 1) i)).2
            (hstepk.block_isMinOn i)
      have hnew_le_old :
          (f + separableSum g)
              (alternating_minimization_partial_state (x k) (x (k + 1)) i (x (k + 1) i)) ≤
            (f + separableSum g)
              (alternating_minimization_partial_state (x k) (x (k + 1)) i (x k i)) := by
        -- Compare the minimizing block value against the old block value.
        simpa [alternating_minimization_block_objective_apply] using
          (isMinOn_iff.mp hfull_min) (x k i) (by simp)
      have hold_old_dom :
          alternating_minimization_partial_state (x k) (x (k + 1)) i (x k i) ∈
            effective_domain (f + separableSum g) := by
        -- The previous prefix state is the mixed state with the old block value.
        rw [← alternating_minimization_prefix_state_old_eq_partial_state x k i]
        exact hold_dom
      have hnew_dom :
          alternating_minimization_partial_state (x k) (x (k + 1)) i (x (k + 1) i) ∈
            effective_domain (f + separableSum g) := by
        -- Descent from a feasible comparison point keeps the updated mixed state finite.
        exact
          mem_effective_domain.mpr <|
            lt_of_le_of_lt hnew_le_old (mem_effective_domain.mp hold_old_dom)
      have hold_old_le :
          (f + separableSum g)
              (alternating_minimization_partial_state (x k) (x (k + 1)) i (x k i)) ≤
            (f + separableSum g) (x k) := by
        -- The inductive bound already controls the previous prefix state.
        rw [← alternating_minimization_prefix_state_old_eq_partial_state x k i]
        exact hold_le
      have hnew_le :
          (f + separableSum g)
              (alternating_minimization_partial_state (x k) (x (k + 1)) i (x (k + 1) i)) ≤
            (f + separableSum g) (x k) :=
        le_trans hnew_le_old hold_old_le
      -- The next prefix state is the mixed state with the minimizing new block value.
      rw [alternating_minimization_prefix_state_new_eq_partial_state x k i]
      exact ⟨hnew_dom, hnew_le⟩

end AlternatingMinimization

/-- A feasible initial iterate and successive composite alternating-minimization steps give an
alternating-minimization trajectory for the full objective `f + separableSum g`. -/
theorem is_alternating_minimization_trajectory_of_composite_steps
    {f : ((i : Fin p) → Ei i) → EReal}
    {g : (i : Fin p) → Ei i → EReal}
    {x : ℕ → (i : Fin p) → Ei i}
    (hx0 : x 0 ∈ effective_domain (f + separableSum g))
    (hstep : ∀ k : ℕ, IsAlternatingMinimizationCompositeStep f g (x k) (x (k + 1))) :
    is_alternating_minimization_trajectory (f + separableSum g) x := by
  -- Build the canonical trajectory owner by propagating feasibility and rewriting each composite
  -- one-block minimizer into the full objective slice.
  refine
    { zero_mem_effective_domain := hx0
      step_isMinOn := ?_ }
  intro k i
  have hxk : x k ∈ effective_domain (f + separableSum g) := by
    induction k with
    | zero =>
        simpa using hx0
    | succ k ih =>
        -- The terminal prefix state of step `k` is exactly `x (k + 1)`.
        simpa using
          (AlternatingMinimization.composite_step_prefix_mem_effective_domain_and_le
            (f := f)
            (g := g)
            (x := x)
            (k := k)
            ih
            (hstep k)
            p
            (le_rfl : p ≤ p)).1
  have hold_dom :
      alternating_minimization_prefix_state x k i.1 ∈
        effective_domain (f + separableSum g) :=
    (AlternatingMinimization.composite_step_prefix_mem_effective_domain_and_le
      (f := f)
      (g := g)
      (x := x)
      (k := k)
      hxk
      (hstep k)
      i.1
      (Nat.le_of_lt i.is_lt)).1
  have hmodel : IsAlternatingMinimizationCompositeModel f g :=
    (hstep k).toIsAlternatingMinimizationCompositeModel
  have hinactive_ne_bot :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then x (k + 1) j else x k j)) ≠ ⊥ := by
    -- Every inactive penalty term avoids `⊥`.
    exact
      EReal.finset_sum_ne_bot
        (Finset.univ.erase i)
        (fun j ↦ g j (if j.1 < i.1 then x (k + 1) j else x k j))
        (fun j _ ↦ (hmodel.g_proper j).ne_bot _)
  have hactive_ne_bot :
      alternating_minimization_composite_block_objective
          f g (x k) (x (k + 1)) i (x k i) ≠
        ⊥ := by
    -- The displayed active block objective is finite below at the old block value.
    simpa [alternating_minimization_composite_block_objective_apply] using
      (EReal.add_ne_bot_iff.2
        ⟨hmodel.f_ne_bot
            (alternating_minimization_partial_state (x k) (x (k + 1)) i (x k i)),
          (hmodel.g_proper i).ne_bot (x k i)⟩)
  have hinactive :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then x (k + 1) j else x k j)) =
        (((∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then x (k + 1) j else x k j)).toReal :
            ℝ) :
          EReal) := by
    -- Express the frozen inactive penalty as a finite constant.
    refine
      inactive_penalty_eq_coe_toReal_of_block_effective_domain
        f g (x k) (x (k + 1)) i
        hinactive_ne_bot
        hactive_ne_bot
        ?_
    rw [← alternating_minimization_prefix_state_old_eq_partial_state x k i]
    exact hold_dom
  -- Transfer the stored composite block minimizer to the full objective slice.
  exact
    (block_objective_minimizer_iff
      f g (x k) (x (k + 1)) i
      hinactive
      (x (k + 1) i)).2
      ((hstep k).block_isMinOn i)

variable (f : ((i : Fin p) → Ei i) → EReal)
variable (g : (i : Fin p) → Ei i → EReal)
variable (x : ℕ → (i : Fin p) → Ei i)

/-- The range of a composite alternating-minimization trajectory from a feasible initial iterate
is bounded if every real sublevel of `f + separableSum g` is bounded. -/
theorem alternating_minimization_composite_trajectory_bounded
    (hlevel :
      ∀ α : ℝ, Bornology.IsBounded {y | (f + separableSum g) y ≤ (α : EReal)})
    (hx0 : x 0 ∈ effective_domain (f + separableSum g))
    (hstep : ∀ k : ℕ, IsAlternatingMinimizationCompositeStep f g (x k) (x (k + 1))) :
    Bornology.IsBounded (Set.range x) := by
  exact
    alternating_minimization_trajectory_range_bounded
      (f + separableSum g)
      x
      hlevel
      (is_alternating_minimization_trajectory_of_composite_steps
        (f := f)
        (g := g)
        hx0
        hstep)

end
