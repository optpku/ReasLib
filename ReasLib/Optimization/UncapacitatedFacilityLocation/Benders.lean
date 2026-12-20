/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming.CappedSimplex
public import ReasLib.Optimization.UncapacitatedFacilityLocation
public import ReasLib.Optimization.UncapacitatedFacilityLocation.Relaxation
public import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benders decomposition for uncapacitated facility location

With the binary opening vector fixed, the assignment subproblem separates
by customer. For each customer its value is the cheapest open facility's
assignment cost when at least one facility is open. The optimality cuts
express these customer values as lower bounds on the corresponding master
variables.

The master problem minimizes the sum of those variables and the opening
costs, with a covering constraint requiring an open facility. For a
nonempty customer set, the master and original problem have the same value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 8.5.
-/

public section

open scoped BigOperators

namespace UncapacitatedFacilityLocation.Benders

variable {m n : ℕ}

/-- The value `z_LP(x)` of the Benders subproblem for the uncapacitated facility-location problem,
represented as an infimum in `WithTop ℝ` so that infeasible subproblems have value `⊤`. -/
@[expose] noncomputable def subproblemValue
    (c : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) : WithTop ℝ :=
  sInf
    ((fun y : Fin m → Fin n → ℝ ↦
        (((∑ i, ∑ j, c i j * y i j) : ℝ) : WithTop ℝ)) ''
      {y | ∀ i, y i ∈ CappedSimplexLP.feasibleSet x})

/-- The value `z_LP^i(x)` of the customer-specific subproblem for customer `i`, again recorded in
`WithTop ℝ` so that infeasibility is represented by `⊤`. -/
@[expose] noncomputable def customerValue
    (c : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ)
    (i : Fin m) : WithTop ℝ :=
  sInf
    ((fun yi : Fin n → ℝ ↦
        (((∑ j, c i j * yi j) : ℝ) : WithTop ℝ)) ''
      CappedSimplexLP.feasibleSet x)

/-- The uncapacitated facility-location feasible set with unit assignment rows, linking bounds,
nonnegative continuous assignments, and binary openings. -/
@[expose] def problemFeasibleSet :
    Set ((Fin m → Fin n → ℝ) × (Fin n → ℝ)) :=
  {xy |
    (∀ i, ∑ j, xy.1 i j = 1) ∧
      (∀ i j, xy.1 i j ≤ xy.2 j) ∧
      (∀ i j, 0 ≤ xy.1 i j) ∧
        ∀ j, xy.2 j = 0 ∨ xy.2 j = 1}

/-- Membership requires unit assignment rows, linking inequalities, nonnegative assignments,
and binary openings. -/
theorem mem_problemFeasibleSet_iff
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)} :
    xy ∈ problemFeasibleSet ↔
      (∀ i, ∑ j, xy.1 i j = 1) ∧
        (∀ i j, xy.1 i j ≤ xy.2 j) ∧
        (∀ i j, 0 ≤ xy.1 i j) ∧
          ∀ j, xy.2 j = 0 ∨ xy.2 j = 1 :=
  Iff.rfl

/-- The minimum-cost uncapacitated facility-location value with continuous assignments and binary
openings, expressed as an infimum in `WithTop ℝ`, with `⊤` for infeasibility. -/
@[expose] noncomputable def problemValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : WithTop ℝ :=
  sInf
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        ((-UncapacitatedFacilityLocation.Relaxation.objective
            (fun i j ↦ -c i j)
            f
            xy : ℝ) : WithTop ℝ)) ''
      problemFeasibleSet)

/-- The facility-location value is the infimum of assignment and opening costs on feasible pairs. -/
theorem problemValue_eq_sInf
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    problemValue c f =
      sInf
        ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
            ((-UncapacitatedFacilityLocation.Relaxation.objective
                (fun i j ↦ -c i j)
                f
                xy : ℝ) : WithTop ℝ)) ''
          problemFeasibleSet) :=
  rfl

/-- The Benders master feasible set on pairs of customer cost bounds `η` and facility openings `x`,
with binary openings, all customer cuts, and the covering inequality. -/
@[expose] def masterFeasibleSet
    (c : Fin m → Fin n → ℝ) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {etax |
    (∀ j, etax.2 j = 0 ∨ etax.2 j = 1) ∧
      (∀ i k, c i k - ∑ j, max (c i k - c i j) 0 * etax.2 j ≤ etax.1 i) ∧
      1 ≤ ∑ j, etax.2 j}

/-- Membership in `masterFeasibleSet c`
expands to the binary opening condition, the Benders optimality cuts, and the feasibility cut
`∑ j, x_j ≥ 1`. -/
theorem mem_masterFeasibleSet_iff
    {c : Fin m → Fin n → ℝ}
    {etax : (Fin m → ℝ) × (Fin n → ℝ)} :
    etax ∈ masterFeasibleSet c ↔
      (∀ j, etax.2 j = 0 ∨ etax.2 j = 1) ∧
        (∀ i k, c i k - ∑ j, max (c i k - c i j) 0 * etax.2 j ≤ etax.1 i) ∧
        1 ≤ ∑ j, etax.2 j :=
  Iff.rfl

/-- The Benders master objective `∑_i η_i + ∑_j f_j x_j` adds customer cost bounds and opening costs. -/
@[expose] def masterObjective
    (f : Fin n → ℝ)
    (etax : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i, etax.1 i) + ∑ j, f j * etax.2 j

/-- The optimal value of the explicit Benders master is the infimum of its objective in `WithTop ℝ`. -/
@[expose] noncomputable def masterValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : WithTop ℝ :=
  sInf
    ((fun etax : (Fin m → ℝ) × (Fin n → ℝ) ↦
        ((masterObjective f etax : ℝ) :
          WithTop ℝ)) ''
      masterFeasibleSet c)

/-- The basis assignment sending one customer entirely to facility `k`. -/
private def openFacilityIndicator
    (k : Fin n) : Fin n → ℝ :=
  fun j ↦ if j = k then 1 else 0

/-- The indicator row for facility `k` has unit sum. -/
private theorem sum_openFacilityIndicator
    (k : Fin n) :
    ∑ j, openFacilityIndicator k j = 1 := by
  -- The indicator row has exactly one nonzero entry, namely the chosen facility.
  simp [openFacilityIndicator]

/-- The assignment cost of the indicator row at facility `k` is the
single coefficient `c i k`. -/
private theorem rowCost_openFacilityIndicator
    (c : Fin m → Fin n → ℝ)
    (i : Fin m)
    (k : Fin n) :
    ∑ j, c i j * openFacilityIndicator k j = c i k := by
  -- The indicator row removes every term except the one at `k`.
  simp [openFacilityIndicator]

/-- If facility `k` is open, then the indicator row at `k` is feasible
for the one-customer subproblem with opening vector `x`. -/
private theorem indicator_mem_customerFeasibleSet
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    {k : Fin n}
    (hk : x k = 1) :
    openFacilityIndicator k ∈ CappedSimplexLP.feasibleSet x :=
  by
  -- The indicator row has unit sum, stays below `x` because `k` is open, and is nonnegative.
  rw [CappedSimplexLP.mem_feasibleSet_iff]
  refine ⟨sum_openFacilityIndicator k, ?_, ?_⟩
  · intro j
    by_cases hj : j = k
    · simp [openFacilityIndicator, hj, hk]
    · rcases hx j with hxj | hxj <;> simp [openFacilityIndicator, hj, hxj]
  · intro j
    by_cases hj : j = k
    · simp [openFacilityIndicator, hj]
    · simp [openFacilityIndicator, hj]

/-- If every facility is closed, then the one-customer feasible set is
empty. -/
theorem customerFeasibleSet_eq_empty_of_allClosed
    {x : Fin n → ℝ}
    (hxClosed : ∀ j, x j = 0) :
    CappedSimplexLP.feasibleSet x = ∅ := by
  -- With all openings zero, nonnegativity and the upper bounds force every row entry to vanish,
  -- contradicting the unit-sum equation.
  ext yi
  constructor
  · intro hyi
    rw [CappedSimplexLP.mem_feasibleSet_iff] at hyi
    rcases hyi with ⟨hsum, hle, hnonneg⟩
    have hallZero : ∀ j, yi j = 0 := by
      intro j
      have hyLeZero : yi j ≤ 0 := by
        simpa [hxClosed j] using hle j
      linarith [hnonneg j, hyLeZero]
    have hsumZero : ∑ j, yi j = 0 := by
      simp [hallZero]
    exact False.elim (by linarith)
  · intro hyi
    cases hyi

/-- A binary opening vector with `∑_j x_j ≥ 1` has at least one open
facility. -/
theorem exists_openFacility_of_one_le_sum
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    (hsum : 1 ≤ ∑ j, x j) :
    ∃ j, x j = 1 := by
  by_contra hnone
  have hallZero : ∀ j, x j = 0 := by
    intro j
    rcases hx j with hxj | hxj
    · exact hxj
    · exact False.elim (hnone ⟨j, hxj⟩)
  have hsumZero : ∑ j, x j = 0 := by
    simp [hallZero]
  linarith

/-- For each customer, a binary opening vector with
`∑_j x_j ≥ 1` contains an open facility minimizing the customer cost among all open facilities. -/
theorem exists_openFacility_argmin
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    (hsum : 1 ≤ ∑ j, x j)
    (i : Fin m) :
    ∃ k : Fin n, x k = 1 ∧ ∀ j, x j = 1 → c i k ≤ c i j := by
  classical
  obtain ⟨j0, hj0⟩ := exists_openFacility_of_one_le_sum hx hsum
  let openFacilities := {j : Fin n // x j = 1}
  have hopenFacilities : Nonempty openFacilities := ⟨⟨j0, hj0⟩⟩
  obtain ⟨k, hkMin⟩ := Finite.exists_min (fun j : openFacilities ↦ c i j)
  refine ⟨k, k.property, ?_⟩
  intro j hj
  exact hkMin ⟨j, hj⟩

/-- An open minimizing facility gives a lower bound on every feasible
one-customer assignment cost. -/
private theorem openArgmin_le_rowCost
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    {i : Fin m}
    {k : Fin n}
    (hkOpen : x k = 1)
    (hkMin : ∀ j, x j = 1 → c i k ≤ c i j)
    {yi : Fin n → ℝ}
    (hyi : yi ∈ CappedSimplexLP.feasibleSet x) :
    c i k ≤ ∑ j, c i j * yi j := by
  let _ := hkOpen
  rw [CappedSimplexLP.mem_feasibleSet_iff] at hyi
  rcases hyi with ⟨hsum, hle, hnonneg⟩
  have htermLe : ∀ j, c i k * yi j ≤ c i j * yi j := by
    intro j
    rcases hx j with hxj | hxj
    · have hyjLeZero : yi j ≤ 0 := by
        simpa [hxj] using hle j
      have hyjZero : yi j = 0 := by
        linarith [hnonneg j, hyjLeZero]
      simp [hyjZero]
    · exact mul_le_mul_of_nonneg_right (hkMin j hxj) (hnonneg j)
  -- Rewrite the minimizing cost as a weighted sum over the feasible row and compare termwise.
  calc
    c i k = c i k * ∑ j, yi j := by rw [hsum, mul_one]
    _ = ∑ j, c i k * yi j := by
          simpa using (Finset.mul_sum Finset.univ (fun j ↦ yi j) (c i k))
    _ ≤ ∑ j, c i j * yi j := Finset.sum_le_sum fun j _ ↦ htermLe j

/-- The one-customer subproblem value equals the open-facility minimum
cost once an open minimizing facility `k` is fixed. -/
theorem customerValue_eq_of_openArgmin
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    {i : Fin m}
    {k : Fin n}
    (hkOpen : x k = 1)
    (hkMin : ∀ j, x j = 1 → c i k ≤ c i j) :
    customerValue c x i =
      ((c i k : ℝ) : WithTop ℝ) := by
  -- The indicator row attains the minimizing open cost, and every feasible row costs at least
  -- that much, so the infimum is squeezed to `c i k`.
  rw [customerValue]
  let S : Set (WithTop ℝ) :=
    ((fun yi : Fin n → ℝ ↦ (((∑ j, c i j * yi j) : ℝ) : WithTop ℝ)) ''
      CappedSimplexLP.feasibleSet x)
  change sInf S = ((c i k : ℝ) : WithTop ℝ)
  have hmem : ((c i k : ℝ) : WithTop ℝ) ∈ S := by
    refine ⟨openFacilityIndicator k,
      indicator_mem_customerFeasibleSet hx hkOpen, ?_⟩
    simp [rowCost_openFacilityIndicator]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
  · exact ⟨((c i k : ℝ) : WithTop ℝ), hmem⟩
  · intro a ha
    rcases ha with ⟨yi, hyi, rfl⟩
    have hle : (c i k : ℝ) ≤ ∑ j, c i j * yi j :=
      openArgmin_le_rowCost c hx hkOpen hkMin hyi
    have hle' : ((c i k : ℝ) : WithTop ℝ) ≤ (((∑ j, c i j * yi j : ℝ)) : WithTop ℝ) := by
      exact (WithTop.coe_le_coe).2 hle
    simpa [WithTop.coe_sum] using hle'
  · intro w hw
    refine ⟨((c i k : ℝ) : WithTop ℝ), hmem, hw⟩

/-- If every facility is closed, then the one-customer subproblem value
is infeasible and therefore equals `⊤`. -/
theorem customerValue_eq_top_of_allClosed
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    (hxClosed : ∀ j, x j = 0)
    (i : Fin m) :
    customerValue c x i = ⊤ := by
  -- The customer feasible set is empty, so the image in `WithTop` is empty as well.
  rw [customerValue,
    customerFeasibleSet_eq_empty_of_allClosed hxClosed]
  simp

/-- Every Benders cut for customer `i` collapses to the single open
minimum bound `c i k ≤ η` once `k` is an open minimizing facility. -/
theorem customerCuts_iff_ge_openArgminCost
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    {i : Fin m}
    {k : Fin n}
    (hkOpen : x k = 1)
    (hkMin : ∀ j, x j = 1 → c i k ≤ c i j)
    {η : ℝ} :
    (∀ k', c i k' - ∑ j, max (c i k' - c i j) 0 * x j ≤ η) ↔ c i k ≤ η := by
  constructor
  · intro hcuts
    have hkCut := hcuts k
    have hsumZero :
        ∑ j, max (c i k - c i j) 0 * x j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hx j with hxj | hxj
      · simp [hxj]
      · have hdiff : c i k - c i j ≤ 0 := by
          linarith [hkMin j hxj]
        simp [hxj, max_eq_right hdiff]
    simpa [hsumZero] using hkCut
  · intro hkEta k'
    have hcoord :
        max (c i k' - c i k) 0 ≤
          ∑ j, max (c i k' - c i j) 0 * x j := by
      have htermNonneg :
          ∀ j, 0 ≤ max (c i k' - c i j) 0 * x j := by
        intro j
        rcases hx j with hxj | hxj <;> simp [hxj]
      have hsingle :
          max (c i k' - c i k) 0 * x k ≤
            ∑ j, max (c i k' - c i j) 0 * x j := by
        exact Finset.single_le_sum (fun j _ ↦ htermNonneg j) (by simp)
      simpa [hkOpen] using hsingle
    have hcutToK :
        c i k' - ∑ j, max (c i k' - c i j) 0 * x j ≤ c i k := by
      refine le_trans (sub_le_sub_left hcoord _) ?_
      by_cases hcase : c i k' - c i k ≤ 0
      · have hmax : max (c i k' - c i k) 0 = 0 := max_eq_right hcase
        rw [hmax]
        linarith
      · have hnonneg : 0 ≤ c i k' - c i k := le_of_not_ge hcase
        have hmax : max (c i k' - c i k) 0 = c i k' - c i k := max_eq_left hnonneg
        rw [hmax]
        ring_nf
        exact le_rfl
    exact le_trans hcutToK hkEta

/-- A feasible customer row bounds every Benders cut from above by its
assignment cost. -/
theorem customerCut_le_rowCost
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    {i : Fin m}
    {yi : Fin n → ℝ}
    (hyi : yi ∈ CappedSimplexLP.feasibleSet x)
    (k : Fin n) :
    c i k - ∑ j, max (c i k - c i j) 0 * x j ≤ ∑ j, c i j * yi j := by
  rw [CappedSimplexLP.mem_feasibleSet_iff] at hyi
  rcases hyi with ⟨hsum, hle, hnonneg⟩
  have htermLe :
      ∀ j, (c i k - c i j) * yi j ≤ max (c i k - c i j) 0 * x j := by
    intro j
    by_cases hcase : c i k - c i j ≤ 0
    · have hleftLeZero : (c i k - c i j) * yi j ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg hcase (hnonneg j)
      have hrightNonneg : 0 ≤ max (c i k - c i j) 0 * x j := by
        rcases hx j with hxj | hxj <;> simp [hxj]
      linarith
    · have hnonneg : 0 ≤ c i k - c i j := le_of_not_ge hcase
      have hmax : max (c i k - c i j) 0 = c i k - c i j := max_eq_left hnonneg
      rw [hmax]
      exact mul_le_mul_of_nonneg_left (hle j) hnonneg
  have hsumLe :
      ∑ j, (c i k - c i j) * yi j ≤
        ∑ j, max (c i k - c i j) 0 * x j := by
    exact Finset.sum_le_sum fun j _ ↦ htermLe j
  have hrewrite :
      c i k - ∑ j, (c i k - c i j) * yi j =
        ∑ j, c i j * yi j := by
    have hmul :
        c i k * ∑ j, yi j = ∑ j, c i k * yi j := by
      simpa using (Finset.mul_sum Finset.univ (fun j ↦ yi j) (c i k))
    calc
      c i k - ∑ j, (c i k - c i j) * yi j =
          c i k * ∑ j, yi j - ∑ j, (c i k - c i j) * yi j := by
            rw [hsum, mul_one]
      _ = ∑ j, c i k * yi j - ∑ j, (c i k - c i j) * yi j := by
            rw [hmul]
      _ = ∑ j, (c i k * yi j - (c i k - c i j) * yi j) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ j, c i j * yi j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  -- Compare the cut coefficients termwise, then simplify the remaining algebra with the row sum.
  calc
    c i k - ∑ j, max (c i k - c i j) 0 * x j ≤
        c i k - ∑ j, (c i k - c i j) * yi j := by
          exact sub_le_sub_left hsumLe _
    _ = ∑ j, c i j * yi j := hrewrite

/-- A globally minimizing facility for customer `i` bounds every
feasible one-customer assignment cost from below. -/
private theorem globalMin_le_rowCost
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    {i : Fin m}
    {k : Fin n}
    (hkMin : ∀ j, c i k ≤ c i j)
    {yi : Fin n → ℝ}
    (hyi : yi ∈ CappedSimplexLP.feasibleSet x) :
    c i k ≤ ∑ j, c i j * yi j := by
  rw [CappedSimplexLP.mem_feasibleSet_iff] at hyi
  rcases hyi with ⟨hsum, _, hnonneg⟩
  have htermLe : ∀ j, c i k * yi j ≤ c i j * yi j := by
    intro j
    exact mul_le_mul_of_nonneg_right (hkMin j) (hnonneg j)
  -- Rewrite the minimizing cost as a weighted sum over the feasible row and compare termwise.
  calc
    c i k = c i k * ∑ j, yi j := by rw [hsum, mul_one]
    _ = ∑ j, c i k * yi j := by
          simpa using (Finset.mul_sum Finset.univ (fun j ↦ yi j) (c i k))
    _ ≤ ∑ j, c i j * yi j := Finset.sum_le_sum fun j _ ↦ htermLe j

/-- Every feasible integer solution opens at least one facility when the
customer set is nonempty. -/
theorem exists_openFacility_of_mem_integerFeasibleSet
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hm : 0 < m)
    (hxy : (y, x) ∈ SimplePlantLocation.feasibleSet _ _) :
    ∃ j, x j = 1 := by
  let i0 : Fin m := ⟨0, hm⟩
  have hyMem : y ∈ SimplePlantLocation.assignmentsForOpenings x := by
    exact (SimplePlantLocation.mem_assignmentsForOpenings_iff x).2 hxy
  obtain ⟨j, hij⟩ :=
    SimplePlantLocation.exists_assignment_eq_one
      hyMem i0
  exact ⟨j,
    SimplePlantLocation.opening_eq_one_of_assignment_eq_one hyMem hij⟩

/-- Once a binary opening vector contains an open facility `k`, the sum
of the opening variables is at least `1`. -/
theorem one_le_sum_of_openFacility
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    {k : Fin n}
    (hk : x k = 1) :
    1 ≤ ∑ j, x j := by
  -- The open coordinate contributes `1`, and every binary coordinate is nonnegative.
  have hnonneg : ∀ j, 0 ≤ x j := by
    intro j
    rcases hx j with hxj | hxj <;> simp [hxj]
  have hsingle : x k ≤ ∑ j, x j := by
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (by simp)
  simpa [hk] using hsingle

/-- Each row of an integer-feasible assignment is feasible for the
corresponding customer subproblem with the same opening vector. -/
theorem row_mem_cappedSimplex_of_mem_integerFeasibleSet
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hxy : (y, x) ∈ SimplePlantLocation.feasibleSet _ _)
    (i : Fin m) :
    y i ∈ CappedSimplexLP.feasibleSet x := by
  -- Repackage the `i`th assignment row into the customer-subproblem owner.
  rcases (SimplePlantLocation.mem_feasibleSet_iff.mp hxy) with
    ⟨hrow, hlink, hbinary, _⟩
  rw [CappedSimplexLP.mem_feasibleSet_iff]
  refine ⟨hrow i, ?_, ?_⟩
  · intro j
    exact hlink i j
  · intro j
    change 0 ≤ (y, x).1 i j
    exact SimplePlantLocation.assignment_nonneg hxy i j

/-- Fixing an open minimizing facility for every customer determines the
global Benders subproblem value. -/
theorem subproblemValue_eq_of_openArgminFamily
    (c : Fin m → Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    (k : Fin m → Fin n)
    (hkOpen : ∀ i, x (k i) = 1)
    (hkMin : ∀ i j, x j = 1 → c i (k i) ≤ c i j) :
    subproblemValue c x =
      (((∑ i, c i (k i)) : ℝ) : WithTop ℝ) := by
  -- The rowwise indicator assignment attains the claimed value, and every feasible matrix has
  -- row costs bounded below by the same chosen open minima.
  rw [subproblemValue]
  let S : Set (WithTop ℝ) :=
    ((fun y : Fin m → Fin n → ℝ ↦
        (((∑ i, ∑ j, c i j * y i j) : ℝ) : WithTop ℝ)) ''
      {y | ∀ i, y i ∈ CappedSimplexLP.feasibleSet x})
  change sInf S = (((∑ i, c i (k i)) : ℝ) : WithTop ℝ)
  have hmem : ((((∑ i, c i (k i)) : ℝ) : WithTop ℝ)) ∈ S := by
    refine ⟨fun i ↦ openFacilityIndicator (k i), ?_, ?_⟩
    · intro i
      exact indicator_mem_customerFeasibleSet hx (hkOpen i)
    · simp [rowCost_openFacilityIndicator]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
  · exact ⟨(((∑ i, c i (k i)) : ℝ) : WithTop ℝ), hmem⟩
  · intro a ha
    rcases ha with ⟨y, hy, rfl⟩
    have hrow :
        ∀ i, c i (k i) ≤ ∑ j, c i j * y i j := by
      intro i
      exact openArgmin_le_rowCost c hx (hkOpen i) (hkMin i) (hy i)
    have hsum :
        ∑ i, c i (k i) ≤ ∑ i, ∑ j, c i j * y i j := by
      exact Finset.sum_le_sum fun i _ ↦ hrow i
    exact (WithTop.coe_le_coe).2 hsum
  · intro w hw
    exact ⟨(((∑ i, c i (k i)) : ℝ) : WithTop ℝ), hmem, hw⟩

/-- If every facility is closed and there is at least one customer, then
the global Benders subproblem is infeasible and its value is `⊤`. -/
theorem subproblemValue_eq_top_of_allClosed
    (c : Fin m → Fin n → ℝ)
    (hm : 0 < m)
    {x : Fin n → ℝ}
    (hxClosed : ∀ j, x j = 0) :
    subproblemValue c x = ⊤ := by
  -- The first customer already has an empty feasible row set, so no global assignment survives.
  let i0 : Fin m := ⟨0, hm⟩
  rw [subproblemValue]
  have hempty :
      {y : Fin m → Fin n → ℝ |
          ∀ i, y i ∈ CappedSimplexLP.feasibleSet x} = ∅ := by
    ext y
    constructor
    · intro hy
      have hy0 := hy i0
      rw [customerFeasibleSet_eq_empty_of_allClosed hxClosed] at hy0
      exact False.elim hy0
    · intro hy
      cases hy
  rw [hempty]
  simp

/-- Choosing one open facility for each customer and assigning that
customer entirely to it yields an integer-feasible solution of the original formulation. -/
private theorem indicatorAssignment_mem_integerFeasibleSet
    {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    (k : Fin m → Fin n)
    (hkOpen : ∀ i, x (k i) = 1) :
    ((fun i ↦ openFacilityIndicator (k i)), x) ∈
      SimplePlantLocation.feasibleSet _ _ := by
  -- Each row is an indicator assignment with unit sum, it respects the opening bounds, and both
  -- assignment and opening variables remain binary.
  rw [SimplePlantLocation.mem_feasibleSet_iff]
  refine ⟨?_, ?_, ?_, hx⟩
  · intro i
    exact sum_openFacilityIndicator (k i)
  · intro i j
    by_cases hj : j = k i
    · simp [openFacilityIndicator, hj, hkOpen i]
    · rcases hx j with hxj | hxj <;> simp [openFacilityIndicator, hj, hxj]
  · intro i j
    by_cases hj : j = k i
    · right
      simp [openFacilityIndicator, hj]
    · left
      simp [openFacilityIndicator, hj]

/-- The Benders subproblem value decomposes as the sum of the `m`
customer-specific subproblem values
`z_LP(x) = ∑_i z_LP^i(x)` for every binary opening vector `x ∈ {0,1}^n`. -/
theorem subproblemValue_eq_sum_customerValue
    (c : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ)
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    subproblemValue c x =
      ∑ i, customerValue c x i := by
  by_cases hopen : ∃ j, x j = 1
  · classical
    -- Choose one open minimizing facility for each customer and compare both sides to the same
    -- fixed-opening cost formula.
    obtain ⟨j0, hj0⟩ := hopen
    have hsum : 1 ≤ ∑ j, x j :=
      one_le_sum_of_openFacility hx hj0
    have hkExists :
        ∀ i : Fin m, ∃ k : Fin n, x k = 1 ∧ ∀ j, x j = 1 → c i k ≤ c i j := by
      intro i
      exact exists_openFacility_argmin c hx hsum i
    choose k hkOpen hkMin using hkExists
    have hglobal :
        subproblemValue c x =
          (((∑ i, c i (k i)) : ℝ) : WithTop ℝ) :=
      subproblemValue_eq_of_openArgminFamily c hx k hkOpen hkMin
    have hrow :
        ∀ i,
          customerValue c x i =
            ((c i (k i) : ℝ) : WithTop ℝ) := by
      intro i
      exact customerValue_eq_of_openArgmin c hx (hkOpen i) (hkMin i)
    -- compare the global and rowwise infima through one shared sum of chosen
    -- open argmin costs instead of repeating `WithTop` normalization on each branch.
    calc
      subproblemValue c x =
          (((∑ i, c i (k i)) : ℝ) : WithTop ℝ) := hglobal
      _ = ∑ i, customerValue c x i := by
            simp [hrow]
  · have hxClosed : ∀ j, x j = 0 := by
      intro j
      rcases hx j with hxj | hxj
      · exact hxj
      · exact False.elim (hopen ⟨j, hxj⟩)
    by_cases hm : m = 0
    · -- With no customers, both the global subproblem and the sum of row values collapse to `0`.
      subst hm
      simp [subproblemValue,
        customerValue]
    · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
      have hglobalTop :
          subproblemValue c x = ⊤ :=
        subproblemValue_eq_top_of_allClosed c hmPos hxClosed
      have hrowTop :
          ∀ i, customerValue c x i = ⊤ := by
        intro i
        exact customerValue_eq_top_of_allClosed c hxClosed i
      let i0 : Fin m := ⟨0, hmPos⟩
      have hsumTop :
          (∑ i, customerValue c x i) = ⊤ := by
        -- One customer row already contributes `⊤`, so the whole sum is `⊤`.
        have hi0 : i0 ∈ Finset.univ := by
          simp [i0]
        rw [← Finset.add_sum_erase Finset.univ
          (customerValue c x) hi0,
          hrowTop i0, top_add]
      exact hglobalTop.trans hsumTop.symm

/-- Source-feasibility is equivalent to rowwise customer-subproblem
feasibility together with binary opening variables. -/
theorem mem_problemFeasibleSet_iff_rows
    {y : Fin m → Fin n → ℝ}
    {x : Fin n → ℝ} :
    (y, x) ∈ problemFeasibleSet ↔
      (∀ i, y i ∈ CappedSimplexLP.feasibleSet x) ∧
        (∀ j, x j = 0 ∨ x j = 1) := by
  -- Repackage the source owner as rowwise customer-subproblem feasibility plus binary openings.
  rw [mem_problemFeasibleSet_iff]
  constructor
  · rintro ⟨hrow, hlink, hnonneg, hx⟩
    refine ⟨?_, hx⟩
    intro i
    rw [CappedSimplexLP.mem_feasibleSet_iff]
    exact ⟨hrow i, fun j ↦ hlink i j, fun j ↦ hnonneg i j⟩
  · rintro ⟨hrow, hx⟩
    refine ⟨?_, ?_, ?_, hx⟩
    · intro i
      exact (CappedSimplexLP.mem_feasibleSet_iff.mp
        (hrow i)).1
    · intro i j
      exact (CappedSimplexLP.mem_feasibleSet_iff.mp
        (hrow i)).2.1 j
    · intro i j
      exact (CappedSimplexLP.mem_feasibleSet_iff.mp
        (hrow i)).2.2 j

/-- Any feasible customer row already forces the opening sum
constraint `1 ≤ ∑ j, x j`. -/
theorem one_le_sum_openings_of_mem_cappedSimplex
    {x : Fin n → ℝ}
    {yi : Fin n → ℝ}
    (hyi : yi ∈ CappedSimplexLP.feasibleSet x) :
    1 ≤ ∑ j, x j := by
  -- Sum the coordinatewise upper bounds `yi j ≤ x j` and use the row equation `∑ yi = 1`.
  rw [CappedSimplexLP.mem_feasibleSet_iff] at hyi
  rcases hyi with ⟨hsum, hle, _⟩
  calc
    1 = ∑ j, yi j := by symm; exact hsum
    _ ≤ ∑ j, x j := Finset.sum_le_sum fun j _ ↦ hle j

/-- Every integer-feasible assignment is also feasible for the
source-facing continuous formulation. -/
theorem mem_problemFeasibleSet_of_mem_integerFeasibleSet
    {y : Fin m → Fin n → ℝ}
    {x : Fin n → ℝ}
    (hxy : (y, x) ∈ SimplePlantLocation.feasibleSet _ _) :
    (y, x) ∈ problemFeasibleSet := by
  -- Keep the same assignment equations, linking inequalities, and binary openings, and recover
  -- nonnegativity from the binary assignment variables.
  rcases (SimplePlantLocation.mem_feasibleSet_iff.mp hxy) with
    ⟨hrow, hlink, _, hx⟩
  rw [mem_problemFeasibleSet_iff]
  refine ⟨hrow, hlink, ?_, hx⟩
  intro i j
  exact SimplePlantLocation.assignment_nonneg hxy i j

/-- With at least one customer, the row costs of a feasible assignment satisfy the Benders master
constraints at the same openings. -/
theorem rowCosts_mem_masterFeasibleSet
    (c : Fin m → Fin n → ℝ)
    (hm : 0 < m)
    {y : Fin m → Fin n → ℝ}
    {x : Fin n → ℝ}
    (hxy : (y, x) ∈ problemFeasibleSet) :
    ((fun i ↦ ∑ j, c i j * y i j), x) ∈
      masterFeasibleSet c := by
  -- The row costs satisfy every optimality cut, and any one feasible row yields the cut
  -- `∑_j x_j ≥ 1` because the customer set is nonempty.
  rcases (mem_problemFeasibleSet_iff_rows.mp hxy) with
    ⟨hrows, hx⟩
  rw [mem_masterFeasibleSet_iff]
  refine ⟨hx, ?_, ?_⟩
  · intro i k
    exact customerCut_le_rowCost c hx (hrows i) k
  · let i0 : Fin m := ⟨0, hm⟩
    exact one_le_sum_openings_of_mem_cappedSimplex (hrows i0)

/-- The source objective equals the Benders objective evaluated at the
row-cost vector `η_i = ∑_j c_ij y_ij`. -/
theorem objective_eq_masterObjective_of_rowCosts
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (y : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) :
    (-UncapacitatedFacilityLocation.Relaxation.objective (fun i j ↦ -c i j) f (y, x) : ℝ) =
      masterObjective f
        ((fun i ↦ ∑ j, c i j * y i j), x) := by
  -- Expanding both objective owners leaves the same assignment-cost plus opening-cost formula.
  simp [UncapacitatedFacilityLocation.Relaxation.objective_mk,
    masterObjective, neg_sub, add_comm]

/-- A family of global row minima together with the coordinatewise lower
bound `min (f j) 0` yields a uniform lower bound on the source objective. -/
private theorem objective_lowerBound_of_mem_problemFeasibleSet
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (kmin : Fin m → Fin n)
    (hkMin : ∀ i j, c i (kmin i) ≤ c i j)
    {y : Fin m → Fin n → ℝ}
    {x : Fin n → ℝ}
    (hxy : (y, x) ∈ problemFeasibleSet) :
    (∑ i, c i (kmin i)) + ∑ j, min (f j) 0 ≤
      (-UncapacitatedFacilityLocation.Relaxation.objective (fun i j ↦ -c i j) f (y, x) : ℝ) := by
  -- Bound the assignment part rowwise by the chosen global minima and bound the opening part
  -- coordinatewise by `min (f j) 0`.
  rcases (mem_problemFeasibleSet_iff_rows.mp hxy) with
    ⟨hrows, hx⟩
  have hrowLower : ∀ i, c i (kmin i) ≤ ∑ j, c i j * y i j := by
    intro i
    exact globalMin_le_rowCost c (hkMin i) (hrows i)
  have hopenLower : ∀ j, min (f j) 0 ≤ f j * x j := by
    intro j
    rcases hx j with hxj | hxj <;> simp [hxj]
  have hsumRows : ∑ i, c i (kmin i) ≤ ∑ i, ∑ j, c i j * y i j := by
    exact Finset.sum_le_sum fun i _ ↦ hrowLower i
  have hsumOpen : ∑ j, min (f j) 0 ≤ ∑ j, f j * x j := by
    exact Finset.sum_le_sum fun j _ ↦ hopenLower j
  calc
    (∑ i, c i (kmin i)) + ∑ j, min (f j) 0 ≤
        (∑ i, ∑ j, c i j * y i j) + ∑ j, f j * x j := by
          exact add_le_add hsumRows hsumOpen
    _ = (-UncapacitatedFacilityLocation.Relaxation.objective (fun i j ↦ -c i j) f (y, x) : ℝ) := by
          symm
          exact objective_eq_masterObjective_of_rowCosts c f y x

/-- Every feasible Benders master point admits a feasible assignment at the same openings
whose total cost is at most the master objective. -/
theorem exists_problemWitness_le_of_mem_masterFeasibleSet
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    {η : Fin m → ℝ}
    {x : Fin n → ℝ}
    (hetax : (η, x) ∈ masterFeasibleSet c) :
    ∃ y : Fin m → Fin n → ℝ,
      (y, x) ∈ problemFeasibleSet ∧
      (((-UncapacitatedFacilityLocation.Relaxation.objective (fun i j ↦ -c i j) f (y, x) : ℝ) :
          WithTop ℝ) ≤
        ((masterObjective f (η, x) : ℝ) :
          WithTop ℝ)) := by
  classical
  -- Choose for each customer an open minimizing facility and use its indicator assignment as the
  -- source witness.
  rcases (mem_masterFeasibleSet_iff.mp hetax) with
    ⟨hx, hcuts, hsum⟩
  have hkExists :
      ∀ i : Fin m, ∃ k : Fin n, x k = 1 ∧ ∀ j, x j = 1 → c i k ≤ c i j := by
    intro i
    exact exists_openFacility_argmin c hx hsum i
  choose k hkOpen hkMin using hkExists
  let y : Fin m → Fin n → ℝ := fun i ↦ openFacilityIndicator (k i)
  have hyInteger :
      (y, x) ∈ SimplePlantLocation.feasibleSet _ _ :=
    indicatorAssignment_mem_integerFeasibleSet hx k hkOpen
  have hySource :
      (y, x) ∈ problemFeasibleSet :=
    mem_problemFeasibleSet_of_mem_integerFeasibleSet hyInteger
  have hkEta : ∀ i, c i (k i) ≤ η i := by
    intro i
    exact
      (customerCuts_iff_ge_openArgminCost c hx (hkOpen i) (hkMin i) (η := η i)).mp
        (hcuts i)
  have hreal :
      masterObjective f
          ((fun i ↦ c i (k i)), x) ≤
        masterObjective f (η, x) := by
    rw [masterObjective,
      masterObjective]
    have hsumEta : ∑ i, c i (k i) ≤ ∑ i, η i := by
      exact Finset.sum_le_sum fun i _ ↦ hkEta i
    linarith
  refine ⟨y, hySource, ?_⟩
  -- Normalize the source objective to the chosen row costs and then compare with the Benders
  -- cuts `c_i(k_i) ≤ η_i`.
  calc
    (((-UncapacitatedFacilityLocation.Relaxation.objective (fun i j ↦ -c i j) f (y, x) : ℝ) :
        WithTop ℝ)) =
        ((masterObjective f
          ((fun i ↦ c i (k i)), x) : ℝ) : WithTop ℝ) := by
            rw [objective_eq_masterObjective_of_rowCosts]
            simp [y, rowCost_openFacilityIndicator,
              masterObjective]
    _ ≤ ((masterObjective f (η, x) : ℝ) :
          WithTop ℝ) := by
            exact (WithTop.coe_le_coe).2 hreal

/-- With at least one customer, the facility-location value equals the explicit Benders master
value for arbitrary real assignment and opening costs. The master uses all customer
optimality cuts, the covering inequality, and binary openings. -/
theorem problemValue_eq_masterValue
    (c : Fin m → Fin n → ℝ)
    (hm : 0 < m)
    (f : Fin n → ℝ) :
    problemValue c f =
      masterValue c f := by
  classical
  -- Compare the objective image sets using feasible witnesses in both directions.
  let sourceSet : Set (WithTop ℝ) :=
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        ((-UncapacitatedFacilityLocation.Relaxation.objective
            (fun i j ↦ -c i j)
            f
            xy : ℝ) : WithTop ℝ)) ''
      problemFeasibleSet)
  let bendersSet : Set (WithTop ℝ) :=
    ((fun etax : (Fin m → ℝ) × (Fin n → ℝ) ↦
        ((masterObjective f etax : ℝ) :
          WithTop ℝ)) ''
      masterFeasibleSet c)
  by_cases hne : Nonempty (Fin n)
  · have hkExists : ∀ i : Fin m, ∃ k : Fin n, ∀ j, c i k ≤ c i j := by
      intro i
      obtain ⟨k, hk⟩ := Finite.exists_min (fun j : Fin n ↦ c i j)
      exact ⟨k, hk⟩
    choose kmin hkMin using hkExists
    let k0 : Fin n := Classical.choice hne
    let x0 : Fin n → ℝ := openFacilityIndicator k0
    let y0 : Fin m → Fin n → ℝ := fun _ ↦ openFacilityIndicator k0
    have hx0 : ∀ j, x0 j = 0 ∨ x0 j = 1 := by
      intro j
      by_cases hj : j = k0
      · right
        simp [x0, openFacilityIndicator, hj]
      · left
        simp [x0, openFacilityIndicator, hj]
    have hk0Open : ∀ i : Fin m, x0 (k0) = 1 := by
      intro i
      simp [x0, openFacilityIndicator]
    have hy0Integer :
        (y0, x0) ∈ SimplePlantLocation.feasibleSet _ _ :=
      indicatorAssignment_mem_integerFeasibleSet hx0 (fun _ ↦ k0) hk0Open
    have hy0Source :
        (y0, x0) ∈ problemFeasibleSet :=
      mem_problemFeasibleSet_of_mem_integerFeasibleSet
        hy0Integer
    have hy0Benders :
        ((fun i ↦ ∑ j, c i j * y0 i j), x0) ∈
          masterFeasibleSet c :=
      rowCosts_mem_masterFeasibleSet c hm hy0Source
    have hSourceNonempty : sourceSet.Nonempty := by
      refine ⟨_, ⟨(y0, x0), hy0Source, rfl⟩⟩
    have hBendersNonempty : bendersSet.Nonempty := by
      refine ⟨_, ⟨((fun i ↦ ∑ j, c i j * y0 i j), x0), hy0Benders, rfl⟩⟩
    have hSourceBddBelow : BddBelow sourceSet := by
      refine ⟨((((∑ i, c i (kmin i)) + ∑ j, min (f j) 0 : ℝ) : WithTop ℝ)), ?_⟩
      rintro _ ⟨⟨y, x⟩, hxy, rfl⟩
      exact
        (WithTop.coe_le_coe).2
          (objective_lowerBound_of_mem_problemFeasibleSet c f kmin hkMin hxy)
    have hBendersBddBelow : BddBelow bendersSet := by
      refine ⟨((((∑ i, c i (kmin i)) + ∑ j, min (f j) 0 : ℝ) : WithTop ℝ)), ?_⟩
      rintro _ ⟨⟨η, x⟩, hetax, rfl⟩
      obtain ⟨y, hySource, hle⟩ :=
        exists_problemWitness_le_of_mem_masterFeasibleSet c f hetax
      exact
        le_trans
          ((WithTop.coe_le_coe).2
            (objective_lowerBound_of_mem_problemFeasibleSet c f kmin hkMin hySource))
          hle
    rw [problemValue_eq_sInf,
      masterValue]
    change sInf sourceSet = sInf bendersSet
    refine le_antisymm ?_ ?_
    · -- Every feasible Benders point is dominated by the source objective of an explicit
      -- indicator-assignment witness.
      exact le_csInf hBendersNonempty fun _ hb ↦ by
        rcases hb with ⟨⟨η, x⟩, hetax, rfl⟩
        obtain ⟨y, hySource, hle⟩ :=
          exists_problemWitness_le_of_mem_masterFeasibleSet c f hetax
        exact le_trans (csInf_le hSourceBddBelow ⟨(y, x), hySource, rfl⟩) hle
    · -- Every source-feasible assignment yields a Benders-feasible row-cost vector with the same
      -- objective value.
      exact le_csInf hSourceNonempty fun _ ha ↦ by
        rcases ha with ⟨⟨y, x⟩, hxy, rfl⟩
        have hrowCosts :
            ((fun i ↦ ∑ j, c i j * y i j), x) ∈
              masterFeasibleSet c :=
          rowCosts_mem_masterFeasibleSet c hm hxy
        have hsInfLe :
            sInf bendersSet ≤
              ((masterObjective f
                  ((fun i ↦ ∑ j, c i j * y i j), x) : ℝ) : WithTop ℝ) :=
          csInf_le hBendersBddBelow
            ⟨((fun i ↦ ∑ j, c i j * y i j), x), hrowCosts, rfl⟩
        simpa [objective_eq_masterObjective_of_rowCosts c f y x] using hsInfLe
  · have huniv : (Finset.univ : Finset (Fin n)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    have hSourceEmpty : sourceSet = ∅ := by
      ext z
      constructor
      · rintro ⟨⟨y, x⟩, hxy, rfl⟩
        let i0 : Fin m := ⟨0, hm⟩
        have hrow :
            ∑ j, y i0 j = 1 :=
          (CappedSimplexLP.mem_feasibleSet_iff.mp
            ((mem_problemFeasibleSet_iff_rows.mp hxy).1 i0)).1
        simp [huniv] at hrow
      · intro hz
        cases hz
    have hBendersEmpty : bendersSet = ∅ := by
      ext z
      constructor
      · rintro ⟨⟨η, x⟩, hetax, rfl⟩
        rcases (mem_masterFeasibleSet_iff.mp
          hetax) with ⟨_, _, hsum⟩
        have : (1 : ℝ) ≤ 0 := by
          simpa [huniv] using hsum
        linarith
      · intro hz
        cases hz
    rw [problemValue_eq_sInf,
      masterValue]
    change sInf sourceSet = sInf bendersSet
    simp [hSourceEmpty, hBendersEmpty]

end UncapacitatedFacilityLocation.Benders
