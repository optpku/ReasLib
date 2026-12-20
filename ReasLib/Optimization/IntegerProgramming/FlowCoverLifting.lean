/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import ReasLib.Algebra.BigOperators.BoundedSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Lifting functions for flow-cover inequalities

The lifting function subtracts from the budget the supremum of the flow-cover
objective at residual capacity `b - z`. For a fixed Boolean selection, the best
attainable flow is the minimum of the selected capacity and the residual capacity.
For nonnegative capacities whose sum exceeds `b`, the lifting function is
nondecreasing on `[0, b]` and bounded above by the identity there. It equals the
identity there when every capacity is at most the excess parameter.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3.
-/

@[expose] public section

open scoped BigOperators

/-- The attainable objective values for an ordered flow-cover with coefficients `a`,
excess `lam` and residual capacity `b - z`. A Boolean selection bounds each
nonnegative flow by its selected coefficient. Each objective value sums the flows
and adds the positive part of `a i - lam` at each unselected coordinate. -/
def flow_cover_lifting_objective_values
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z : ℝ) : Set ℝ :=
  {v | ∃ x : Fin t → Bool, ∃ y : Fin t → ℝ,
      (∀ i, 0 ≤ y i) ∧
        (∑ i, y i) ≤ b - z ∧
        (∀ i, y i ≤ a i * (if x i then (1 : ℝ) else 0)) ∧
          v =
            ∑ i, (y i + max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0))}

/-- A real value belongs to the attainable set exactly when a Boolean selection
and a nonnegative flow satisfy the residual capacity and coordinate bounds
and the value equals the sum of the flows and the excess at unselected coordinates. -/
@[simp] theorem mem_flow_cover_lifting_objective_values_iff
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z v : ℝ) :
    v ∈ flow_cover_lifting_objective_values b lam a z ↔
      ∃ x : Fin t → Bool, ∃ y : Fin t → ℝ,
        (∀ i, 0 ≤ y i) ∧
          (∑ i, y i) ≤ b - z ∧
          (∀ i, y i ≤ a i * (if x i then (1 : ℝ) else 0)) ∧
            v =
              ∑ i, (y i + max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0)) := Iff.rfl

/-- The ordered flow-cover lifting function is `b` minus the real supremum of the
attainable objective values at residual capacity `b - z`. -/
noncomputable def flow_cover_lifting_function
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z : ℝ) : ℝ :=
  b - sSup (flow_cover_lifting_objective_values b lam a z)


/-- The capacity captured by a Boolean selector after fixing the ordered
cover coefficients. -/
def selectorCapacity
    {t : ℕ} (a : Fin t → ℝ) (x : Fin t → Bool) : ℝ :=
  ∑ i, a i * (if x i then (1 : ℝ) else 0)

/-- The flow-cover penalty paid by the coordinates a selector leaves off. -/
def selectorPenalty
    {t : ℕ} (lam : ℝ) (a : Fin t → ℝ) (x : Fin t → Bool) : ℝ :=
  ∑ i, max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0)

/-- The selector-only objective obtained after maximizing over feasible
`y` for a fixed Boolean selector `x`. -/
def selectorObjective
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z : ℝ) (x : Fin t → Bool) : ℝ :=
  min (b - z) (selectorCapacity a x) + selectorPenalty lam a x

/-- The threshold selector with cutoff `k` turns off the first `k`
ordered positions and turns on every later one. -/
def thresholdSelector
    {t : ℕ} (k : ℕ) : Fin t → Bool :=
  fun i ↦ decide (k ≤ i.1)

/-- Every feasible witness value is bounded above by the selector-only
objective attached to the same Boolean selector. -/
theorem objectiveValue_le_selectorObjective
    {t : ℕ} {b lam z v : ℝ} {a : Fin t → ℝ}
    (hv : v ∈ flow_cover_lifting_objective_values b lam a z) :
    ∃ x, v ≤ selectorObjective b lam a z x := by
  rcases (mem_flow_cover_lifting_objective_values_iff b lam a z v).1 hv with
    ⟨x, y, hy_nonneg, hy_sum, hy_cap, hv_eq⟩
  refine ⟨x, ?_⟩
  have hy_sum_le_capacity : ∑ i : Fin t, y i ≤ selectorCapacity a x := by
    -- Summing the coordinate bounds compares the feasible fill with the selected capacity.
    unfold selectorCapacity
    exact Finset.sum_le_sum fun i _ ↦ hy_cap i
  have hy_sum_le_min :
      ∑ i : Fin t, y i ≤ min (b - z) (selectorCapacity a x) :=
    le_min hy_sum hy_sum_le_capacity
  -- Replace the original objective by the selector-only value using the two sum bounds.
  calc
    v = (∑ i : Fin t, y i) +
          ∑ i : Fin t,
            max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0) := by
          rw [hv_eq, Finset.sum_add_distrib]
    _ ≤ min (b - z) (selectorCapacity a x) +
          ∑ i : Fin t,
            max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0) := by
          gcongr
    _ = selectorObjective b lam a z x := by
          rw [selectorObjective, selectorPenalty]

/-- Every selector objective is realized by some feasible `y` whose total
fill is exactly the corresponding clipped capacity. -/
theorem selectorObjective_mem
    {t : ℕ} {b lam z : ℝ} {a : Fin t → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i)
    (hd_nonneg : 0 ≤ b - z)
    (x : Fin t → Bool) :
    selectorObjective b lam a z x ∈ flow_cover_lifting_objective_values b lam a z := by
  let w : Fin t → ℝ := fun i ↦ a i * (if x i then (1 : ℝ) else 0)
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hxi : x i
    · simp [w, hxi, ha_nonneg i]
    · simp [w, hxi]
  have hcapacity_nonneg : 0 ≤ ∑ i : Fin t, w i :=
    Finset.sum_nonneg fun i _ ↦ hw_nonneg i
  have htarget_nonneg :
      0 ≤ min (b - z) (∑ i : Fin t, w i) :=
    le_min hd_nonneg hcapacity_nonneg
  obtain ⟨y, hy_nonneg, hy_le, hy_sum⟩ :=
    Fin.exists_bounded_sum_eq
      (w := w)
      hw_nonneg
      htarget_nonneg
      (min_le_right _ _)
  have hy_sum_le_rhs : (∑ i : Fin t, y i) ≤ b - z := by
    rw [hy_sum]
    exact min_le_left _ _
  refine (mem_flow_cover_lifting_objective_values_iff b lam a z
      (selectorObjective b lam a z x)).2 ?_
  refine ⟨x, y, hy_nonneg, hy_sum_le_rhs, ?_, ?_⟩
  · -- Each constructed fill stays below the selected capacity on its coordinate.
    intro i
    simpa [w] using hy_le i
  · have hy_sum' :
        ∑ i : Fin t, y i = min (b - z) (selectorCapacity a x) := by
      simpa [selectorCapacity, w] using hy_sum
    -- Substitute the exact clipped fill sum back into the objective formula.
    calc
      selectorObjective b lam a z x
          = (∑ i : Fin t, y i) + selectorPenalty lam a x := by
              rw [selectorObjective, hy_sum']
      _ =
          ∑ i : Fin t,
            (y i + max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0)) := by
              rw [selectorPenalty, Finset.sum_add_distrib]

/-- The objective-value set is always bounded above by the residual demand
plus the total positive-part penalty. -/
theorem flow_cover_lifting_objective_values_bddAbove
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ) (z : ℝ) :
    BddAbove (flow_cover_lifting_objective_values b lam a z) := by
  refine ⟨(b - z) + ∑ i : Fin t, max (a i - lam) 0, ?_⟩
  intro v hv
  rcases (mem_flow_cover_lifting_objective_values_iff b lam a z v).1 hv with
    ⟨x, y, hy_nonneg, hy_sum, hy_cap, hv_eq⟩
  have hpenalty_le :
      (∑ i : Fin t,
          max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0)) ≤
        ∑ i : Fin t, max (a i - lam) 0 := by
    -- Each selector factor is either `0` or `1`, so the penalty never exceeds the full sum.
    refine Finset.sum_le_sum ?_
    intro i hi
    cases hxi : x i <;> simp [hxi]
  -- Bound the feasible fill by `b - z` and the penalty by the total positive-part sum.
  rw [hv_eq, Finset.sum_add_distrib]
  linarith

/-- Reindexing the Boolean selectors and continuous fills by a finite equivalence
preserves the set of attainable flow-cover lifting objective values. -/
theorem flowCoverLiftingObjectiveValues_comp_equiv
    {m n : ℕ} (e : Fin m ≃ Fin n) (b lam z : ℝ) (a : Fin n → ℝ) :
    flow_cover_lifting_objective_values b lam (a ∘ e) z =
      flow_cover_lifting_objective_values b lam a z := by
  -- Transport both Boolean selectors and continuous fills along the coordinate equivalence.
  ext v
  constructor
  · intro hv
    rcases (mem_flow_cover_lifting_objective_values_iff b lam (a ∘ e) z v).1 hv with
      ⟨x, y, hy_nonneg, hy_sum, hy_cap, rfl⟩
    refine (mem_flow_cover_lifting_objective_values_iff b lam a z _).2 ?_
    refine ⟨x ∘ e.symm, y ∘ e.symm, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hy_nonneg (e.symm i)
    · simpa [Equiv.sum_comp] using hy_sum
    · intro i
      simpa [Function.comp_def] using hy_cap (e.symm i)
    · refine Fintype.sum_equiv e _ _ ?_
      intro i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · intro hv
    rcases (mem_flow_cover_lifting_objective_values_iff b lam a z v).1 hv with
      ⟨x, y, hy_nonneg, hy_sum, hy_cap, rfl⟩
    refine (mem_flow_cover_lifting_objective_values_iff b lam (a ∘ e) z _).2 ?_
    refine ⟨x ∘ e, y ∘ e, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hy_nonneg (e i)
    · simpa [Equiv.sum_comp] using hy_sum
    · intro i
      simpa [Function.comp_def] using hy_cap (e i)
    · refine Fintype.sum_equiv e.symm _ _ ?_
      intro i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- The flow-cover lifting function is invariant under a finite equivalence of its coordinates. -/
theorem flowCoverLiftingFunction_comp_equiv
    {m n : ℕ} (e : Fin m ≃ Fin n) (b lam z : ℝ) (a : Fin n → ℝ) :
    flow_cover_lifting_function b lam (a ∘ e) z =
      flow_cover_lifting_function b lam a z := by
  -- Rewrite the optimization set through the preceding reindexing identity.
  rw [flow_cover_lifting_function, flow_cover_lifting_function,
    flowCoverLiftingObjectiveValues_comp_equiv e b lam z a]

/-- For nonnegative capacities whose sum exceeds `b`, the flow-cover lifting function
is bounded above by the identity on `[0, b]`. -/
theorem flowCoverLiftingFunction_le_self
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i)
    (hcover : b < ∑ i, a i)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) :
    flow_cover_lifting_function b lam a z ≤ z := by
  let allSelected : Fin t → Bool := fun _ ↦ true
  have hdemand_nonneg : 0 ≤ b - z := by
    linarith [hz.2]
  have hdemand_le_capacity : b - z ≤ ∑ i, a i := by
    linarith [hz.1, hcover]
  have hobjective : selectorObjective b lam a z allSelected = b - z := by
    -- Selecting every coordinate removes all penalties and leaves exactly the residual demand.
    simp [allSelected, selectorObjective, selectorCapacity, selectorPenalty,
      min_eq_left hdemand_le_capacity]
  have hmem : b - z ∈ flow_cover_lifting_objective_values b lam a z := by
    rw [← hobjective]
    exact selectorObjective_mem ha_nonneg hdemand_nonneg allSelected
  have hsup : b - z ≤ sSup (flow_cover_lifting_objective_values b lam a z) :=
    le_csSup (flow_cover_lifting_objective_values_bddAbove b lam a z) hmem
  -- Subtracting the supremum reverses the witness bound into `f z ≤ z`.
  rw [flow_cover_lifting_function]
  linarith

/-- For nonnegative capacities, increasing the lifted coordinate from `u` to `v`
can only increase the flow-cover lifting value as long as `v ≤ b`. -/
theorem flowCoverLiftingFunction_mono
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i)
    {u v : ℝ} (huv : u ≤ v) (hv : v ≤ b) :
    flow_cover_lifting_function b lam a u ≤
      flow_cover_lifting_function b lam a v := by
  let Su := flow_cover_lifting_objective_values b lam a u
  let Sv := flow_cover_lifting_objective_values b lam a v
  have hsubset : Sv ⊆ Su := by
    intro q hq
    rcases (mem_flow_cover_lifting_objective_values_iff b lam a v q).1 hq with
      ⟨x, y, hy_nonneg, hy_sum, hy_cap, hq_eq⟩
    refine (mem_flow_cover_lifting_objective_values_iff b lam a u q).2 ?_
    refine ⟨x, y, hy_nonneg, ?_, hy_cap, hq_eq⟩
    linarith
  have hSv_nonempty : Sv.Nonempty := by
    let allSelected : Fin t → Bool := fun _ ↦ true
    have hdemand_nonneg : 0 ≤ b - v := by
      linarith
    refine ⟨selectorObjective b lam a v allSelected, ?_⟩
    simpa [Sv] using selectorObjective_mem ha_nonneg hdemand_nonneg allSelected
  have hSu_bdd : BddAbove Su := by
    simpa [Su] using flow_cover_lifting_objective_values_bddAbove b lam a u
  have hsup : sSup Sv ≤ sSup Su := by
    refine csSup_le hSv_nonempty ?_
    intro q hq
    exact le_csSup hSu_bdd (hsubset hq)
  -- The common leading constant turns monotonicity of the suprema into monotonicity of `f`.
  simp only [flow_cover_lifting_function]
  simpa [Su, Sv] using sub_le_sub_left hsup b

/-- For nonnegative capacities whose sum exceeds `b`, the flow-cover lifting function
is the identity on `[0, b]` if every capacity is at most the excess parameter `lam`. -/
theorem flowCoverLiftingFunction_eq_self_of_forall_le
    {t : ℕ} (b lam : ℝ) (a : Fin t → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i)
    (hcover : b < ∑ i, a i)
    (ha_le : ∀ i, a i ≤ lam)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) :
    flow_cover_lifting_function b lam a z = z := by
  let S := flow_cover_lifting_objective_values b lam a z
  let allSelected : Fin t → Bool := fun _ ↦ true
  have hdemand_nonneg : 0 ≤ b - z := by
    linarith [hz.2]
  have hS_nonempty : S.Nonempty := by
    refine ⟨selectorObjective b lam a z allSelected, ?_⟩
    simpa [S] using selectorObjective_mem ha_nonneg hdemand_nonneg allSelected
  have hobjective_upper : ∀ {q : ℝ}, q ∈ S → q ≤ b - z := by
    intro q hq
    rcases (mem_flow_cover_lifting_objective_values_iff b lam a z q).1 hq with
      ⟨x, y, hy_nonneg, hy_sum, hy_cap, hq_eq⟩
    have hpenalty_zero :
        ∑ i : Fin t, max (a i - lam) 0 * (1 - if x i then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [max_eq_right]
      · simp
      · exact sub_nonpos.mpr (ha_le i)
    rw [hq_eq, Finset.sum_add_distrib, hpenalty_zero, add_zero]
    exact hy_sum
  have hsup_upper : sSup S ≤ b - z := by
    refine csSup_le hS_nonempty ?_
    intro q hq
    exact hobjective_upper hq
  have hlower : z ≤ flow_cover_lifting_function b lam a z := by
    rw [flow_cover_lifting_function]
    simpa [S] using sub_le_sub_left hsup_upper b
  -- Combine the universal upper bound with the all-selected witness bound.
  exact le_antisymm
    (flowCoverLiftingFunction_le_self b lam a ha_nonneg hcover hz)
    hlower

end
