/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Reduced-cost bounds for bounded integer variables

For a maximization objective in reduced-cost form, sign conditions make each
nonbasic term a nonpositive contribution to the objective. A known lower
bound on the optimum limits the loss from any single term. This gives a floor
upper bound on a variable nonbasic at zero and a ceiling-based lower bound on
a variable nonbasic at its upper bound when its reduced cost is nonzero.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 9.5.
-/

public section

open scoped BigOperators

namespace ReducedCostBounds

open scoped BigOperators

variable {ι : Type*}

/-- The reduced-cost form of the objective in the bounded reduced-cost problem, where `N0` indexes the nonbasic
variables fixed at `0` and `Nu` indexes the nonbasic variables fixed at their upper bounds. -/
def reducedCostObjective
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ) : ℝ :=
  zBar +
    Finset.sum N0 (fun j ↦ cBar j * (x j : ℝ)) +
    Finset.sum Nu (fun j ↦ cBar j * ((x j - u j : ℤ) : ℝ))

/-- The bounded integer feasible points `x` with `0 ≤ x j ≤ u j` for every variable. -/
def feasible
    (u : ι → ℤ)
    (x : ι → ℤ) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j ≤ u j

/-- The attainable objective values of the bounded reduced-cost problem on bounded integer feasible points. -/
def objectiveValues
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ) : Set ℝ :=
  {r | ∃ x : ι → ℤ,
      feasible u x ∧
        reducedCostObjective N0 Nu u zBar cBar x = r}

/-- Membership in `objectiveValues N0 Nu u zBar cBar` means that a bounded integer
feasible point attains the value `r`. -/
theorem memObjectiveValuesIff
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ)
    (r : ℝ) :
    r ∈ objectiveValues N0 Nu u zBar cBar ↔
      ∃ x : ι → ℤ,
        feasible u x ∧
          reducedCostObjective N0 Nu u zBar cBar x = r :=
  Iff.rfl

/-- A known lower bound `zUnder` for the integer program of the bounded reduced-cost problem is any real number that
lies below an attained objective value of a bounded integer feasible point. -/
def hasLowerBound
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar zUnder : ℝ)
    (cBar : ι → ℝ) : Prop :=
  ∃ r ∈ objectiveValues N0 Nu u zBar cBar, zUnder ≤ r

/-- `hasLowerBound N0 Nu u zBar zUnder cBar` unfolds to the original witness form:
some bounded integer feasible point has objective value at least `zUnder`. -/
theorem hasLowerBoundIff
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar zUnder : ℝ)
    (cBar : ι → ℝ) :
    hasLowerBound N0 Nu u zBar zUnder cBar ↔
      ∃ y : ι → ℤ,
        feasible u y ∧
          zUnder ≤ reducedCostObjective N0 Nu u zBar cBar y := by
  constructor
  · rintro ⟨r, hr, hz⟩
    rcases (memObjectiveValuesIff N0 Nu u zBar cBar r).1 hr with
      ⟨y, hy, rfl⟩
    exact ⟨y, hy, hz⟩
  · rintro ⟨y, hy, hz⟩
    refine ⟨reducedCostObjective N0 Nu u zBar cBar y, ?_, hz⟩
    exact (memObjectiveValuesIff N0 Nu u zBar cBar
      (reducedCostObjective N0 Nu u zBar cBar y)).2 ⟨y, hy, rfl⟩

/-- A bounded integer feasible point is optimal for the bounded reduced-cost problem when its objective value is the
greatest value attained on the bounded integer feasible region. -/
def optimalSolution
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ) : Prop :=
  feasible u x ∧
    IsGreatest
      (objectiveValues N0 Nu u zBar cBar)
      (reducedCostObjective N0 Nu u zBar cBar x)

/-- `optimalSolution N0 Nu u zBar cBar x` records feasibility of `x` together
with maximality of its attained objective value. -/
theorem optimalSolutionIff
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ) :
    optimalSolution N0 Nu u zBar cBar x ↔
      feasible u x ∧
        IsGreatest
          (objectiveValues N0 Nu u zBar cBar)
          (reducedCostObjective N0 Nu u zBar cBar x) :=
  Iff.rfl

/-- The canonical `IsGreatest` formulation of optimality is equivalent to the source-facing
quantifier form used by the original statement pipeline. -/
theorem optimalSolutionIffForall
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ) :
    optimalSolution N0 Nu u zBar cBar x ↔
      feasible u x ∧
        ∀ y : ι → ℤ,
          feasible u y →
            reducedCostObjective N0 Nu u zBar cBar y ≤
              reducedCostObjective N0 Nu u zBar cBar x := by
  constructor
  · rintro ⟨hx, hxGreatest⟩
    refine ⟨hx, ?_⟩
    intro y hy
    exact hxGreatest.2 <|
      (memObjectiveValuesIff N0 Nu u zBar cBar
        (reducedCostObjective N0 Nu u zBar cBar y)).2 ⟨y, hy, rfl⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    refine ⟨?_, ?_⟩
    · exact (memObjectiveValuesIff N0 Nu u zBar cBar
        (reducedCostObjective N0 Nu u zBar cBar x)).2 ⟨x, hx, rfl⟩
    · intro r hr
      rcases (memObjectiveValuesIff N0 Nu u zBar cBar r).1 hr with
        ⟨y, hy, hyr⟩
      simpa [hyr] using hmax y hy

namespace OptimalSolution

/-- An optimal solution of the bounded reduced-cost problem is bounded integer feasible. -/
theorem feasible
    {N0 Nu : Finset ι}
    {u : ι → ℤ}
    {zBar : ℝ}
    {cBar : ι → ℝ}
    {x : ι → ℤ}
    (hopt : optimalSolution N0 Nu u zBar cBar x) :
    feasible u x :=
  hopt.1

/-- The objective value of an optimal solution dominates the objective value of every bounded
integer feasible point. -/
theorem objectiveLe
    {N0 Nu : Finset ι}
    {u : ι → ℤ}
    {zBar : ℝ}
    {cBar : ι → ℝ}
    {x y : ι → ℤ}
    (hopt : optimalSolution N0 Nu u zBar cBar x)
    (hy : ReducedCostBounds.feasible u y) :
    reducedCostObjective N0 Nu u zBar cBar y ≤
      reducedCostObjective N0 Nu u zBar cBar x :=
  hopt.2.2 <|
    (memObjectiveValuesIff N0 Nu u zBar cBar
      (reducedCostObjective N0 Nu u zBar cBar y)).2 ⟨y, hy, rfl⟩

end OptimalSolution

/-- A lower bound in the sense of the bounded reduced-cost problem is witnessed by a bounded integer feasible point
whose objective value is at least `zUnder`. -/
theorem HasLowerBound.existsFeasible
    {N0 Nu : Finset ι}
    {u : ι → ℤ}
    {zBar zUnder : ℝ}
    {cBar : ι → ℝ}
    (hLower : hasLowerBound N0 Nu u zBar zUnder cBar) :
    ∃ y : ι → ℤ,
      feasible u y ∧
        zUnder ≤ reducedCostObjective N0 Nu u zBar cBar y :=
  (hasLowerBoundIff N0 Nu u zBar zUnder cBar).1 hLower

/--  every `N0` reduced-cost summand is nonpositive at a feasible point,
because the reduced cost is nonpositive and the variable value is nonnegative. -/
lemma zeroSummandNonpos
    (N0 : Finset ι)
    (u : ι → ℤ)
    (cBar : ι → ℝ)
    (x : ι → ℤ)
    (hN0 : ∀ j ∈ N0, cBar j ≤ 0)
    (hfeas : feasible u x)
    {k : ι}
    (hk : k ∈ N0) :
    cBar k * (x k : ℝ) ≤ 0 := by
  -- Cast feasibility to `ℝ` so the summand sign follows from the reduced-cost sign.
  have hxk_nonneg : 0 ≤ (x k : ℝ) := by
    exact_mod_cast (hfeas k).1
  exact mul_nonpos_of_nonpos_of_nonneg (hN0 k hk) hxk_nonneg

/--  every `Nu` reduced-cost summand is nonpositive at a feasible point,
because the reduced cost is nonnegative and the slack `x k - u k` is nonpositive. -/
lemma upperSummandNonpos
    (Nu : Finset ι)
    (u : ι → ℤ)
    (cBar : ι → ℝ)
    (x : ι → ℤ)
    (hNu : ∀ j ∈ Nu, 0 ≤ cBar j)
    (hfeas : feasible u x)
    {k : ι}
    (hk : k ∈ Nu) :
    cBar k * (((x k - u k : ℤ) : ℝ)) ≤ 0 := by
  -- The slack is nonpositive because feasibility gives `x k ≤ u k`.
  have hxk_sub_nonpos : (((x k - u k : ℤ) : ℝ)) ≤ 0 := by
    exact_mod_cast sub_nonpos.mpr (hfeas k).2
  exact mul_nonpos_of_nonneg_of_nonpos (hNu k hk) hxk_sub_nonpos

/--  isolating one `N0` summand shows that the reduced-cost objective is
bounded above by the contribution of that single nonbasic-at-zero variable. -/
lemma objectiveLeZeroPivot
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ)
    (hN0 : ∀ j ∈ N0, cBar j ≤ 0)
    (hNu : ∀ j ∈ Nu, 0 ≤ cBar j)
    (hfeas : feasible u x)
    {j : ι}
    (hj : j ∈ N0) :
    reducedCostObjective N0 Nu u zBar cBar x ≤
      zBar + cBar j * (x j : ℝ) := by
  classical
  -- Every summand except the pivot is nonpositive, so removing them can only increase the bound.
  have hN0_rest :
      Finset.sum (N0.erase j) (fun k ↦ cBar k * (x k : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    exact zeroSummandNonpos N0 u cBar x hN0 hfeas (Finset.mem_of_mem_erase hk)
  have hNu_all :
      Finset.sum Nu (fun k ↦ cBar k * (((x k - u k : ℤ) : ℝ))) ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    exact upperSummandNonpos Nu u cBar x hNu hfeas hk
  -- Split the `N0` sum at `j` and discard the remaining nonpositive contributions.
  have hsplit :
      reducedCostObjective N0 Nu u zBar cBar x =
        zBar + cBar j * (x j : ℝ) +
          Finset.sum (N0.erase j) (fun k ↦ cBar k * (x k : ℝ)) +
          Finset.sum Nu (fun k ↦ cBar k * (((x k - u k : ℤ) : ℝ))) := by
    rw [reducedCostObjective, ← Finset.add_sum_erase N0
      (fun k ↦ cBar k * (x k : ℝ)) hj]
    ring
  rw [hsplit]
  linarith

/--  isolating one `Nu` summand shows that the reduced-cost objective is
bounded above by the contribution of that single nonbasic-at-upper-bound variable. -/
lemma objectiveLeUpperPivot
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ)
    (hN0 : ∀ j ∈ N0, cBar j ≤ 0)
    (hNu : ∀ j ∈ Nu, 0 ≤ cBar j)
    (hfeas : feasible u x)
    {j : ι}
    (hj : j ∈ Nu) :
    reducedCostObjective N0 Nu u zBar cBar x ≤
      zBar + cBar j * (((x j - u j : ℤ) : ℝ)) := by
  classical
  -- Every summand except the pivot is nonpositive, so removing them can only increase the bound.
  have hN0_all :
      Finset.sum N0 (fun k ↦ cBar k * (x k : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    exact zeroSummandNonpos N0 u cBar x hN0 hfeas hk
  have hNu_rest :
      Finset.sum (Nu.erase j) (fun k ↦ cBar k * (((x k - u k : ℤ) : ℝ))) ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    exact upperSummandNonpos Nu u cBar x hNu hfeas (Finset.mem_of_mem_erase hk)
  -- Split the `Nu` sum at `j` and discard the remaining nonpositive contributions.
  have hsplit :
      reducedCostObjective N0 Nu u zBar cBar x =
        zBar + Finset.sum N0 (fun k ↦ cBar k * (x k : ℝ)) +
          cBar j * (((x j - u j : ℤ) : ℝ)) +
          Finset.sum (Nu.erase j) (fun k ↦ cBar k * (((x k - u k : ℤ) : ℝ))) := by
    rw [reducedCostObjective, ← Finset.add_sum_erase Nu
      (fun k ↦ cBar k * (((x k - u k : ℤ) : ℝ))) hj]
    ring
  rw [hsplit]
  linarith

/--  in an optimal solution of the bounded pure integer program, every
nonbasic variable indexed by `N0` with nonzero reduced cost satisfies the displayed floor upper
bound. -/
theorem nonbasicAtZeroVariableBound
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar zUnder : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ)
    (hopt : optimalSolution N0 Nu u zBar cBar x)
    (hLower : hasLowerBound N0 Nu u zBar zUnder cBar)
    (hdisj : Disjoint N0 Nu)
    (hN0 : ∀ j ∈ N0, cBar j ≤ 0)
    (hNu : ∀ j ∈ Nu, 0 ≤ cBar j)
    {j : ι}
    (hj : j ∈ N0)
    (hcj : cBar j ≠ 0) :
    x j ≤ Int.floor ((zBar - zUnder) / (-cBar j)) := by
  -- The source statement includes the disjoint nonbasic partition; keep that hypothesis in scope.
  have _ : Disjoint N0 Nu := hdisj
  -- Compare the optimal objective value with the lower-bound witness.
  have hfeas : feasible u x := OptimalSolution.feasible hopt
  rcases HasLowerBound.existsFeasible hLower with ⟨y, hy, hyLower⟩
  have hzUnder_le_obj :
      zUnder ≤ reducedCostObjective N0 Nu u zBar cBar x := by
    exact hyLower.trans (OptimalSolution.objectiveLe hopt hy)
  -- Isolate the `j`-summand and use the reduced-cost sign to discard all others.
  have hobj_le_pivot :
      reducedCostObjective N0 Nu u zBar cBar x ≤
        zBar + cBar j * (x j : ℝ) :=
    objectiveLeZeroPivot N0 Nu u zBar cBar x hN0 hNu hfeas hj
  have hcj_neg : cBar j < 0 := lt_of_le_of_ne (hN0 j hj) hcj
  have hneg_pos : 0 < -cBar j := by
    linarith
  -- Rearrange the objective sandwich into a bound on the single variable.
  have hscaled : (-cBar j) * (x j : ℝ) ≤ zBar - zUnder := by
    linarith
  have hdiv : (x j : ℝ) ≤ (zBar - zUnder) / (-cBar j) := by
    exact (le_div_iff₀ hneg_pos).2 (by simpa [mul_comm] using hscaled)
  exact Int.le_floor.mpr hdiv

/--  in an optimal solution of the bounded pure integer program, every
nonbasic variable indexed by `Nu` with nonzero reduced cost satisfies the displayed ceiling lower
bound. -/
lemma nonbasicAtUpperVariableBound
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar zUnder : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ)
    (hopt : optimalSolution N0 Nu u zBar cBar x)
    (hLower : hasLowerBound N0 Nu u zBar zUnder cBar)
    (hdisj : Disjoint N0 Nu)
    (hN0 : ∀ j ∈ N0, cBar j ≤ 0)
    (hNu : ∀ j ∈ Nu, 0 ≤ cBar j)
    {j : ι}
    (hj : j ∈ Nu)
    (hcj : cBar j ≠ 0) :
    u j - Int.ceil ((zBar - zUnder) / cBar j) ≤ x j := by
  -- The source statement includes the disjoint nonbasic partition; keep that hypothesis in scope.
  have _ : Disjoint N0 Nu := hdisj
  -- Compare the optimal objective value with the lower-bound witness.
  have hfeas : feasible u x := OptimalSolution.feasible hopt
  rcases HasLowerBound.existsFeasible hLower with ⟨y, hy, hyLower⟩
  have hzUnder_le_obj :
      zUnder ≤ reducedCostObjective N0 Nu u zBar cBar x := by
    exact hyLower.trans (OptimalSolution.objectiveLe hopt hy)
  -- Isolate the `j`-summand and convert it into the nonnegative slack `u j - x j`.
  have hobj_le_pivot :
      reducedCostObjective N0 Nu u zBar cBar x ≤
        zBar + cBar j * (((x j - u j : ℤ) : ℝ)) :=
    objectiveLeUpperPivot N0 Nu u zBar cBar x hN0 hNu hfeas hj
  have hcj_pos : 0 < cBar j := lt_of_le_of_ne (hNu j hj) (by simpa [eq_comm] using hcj)
  have hsub_int : (x j - u j : ℤ) = -((u j - x j : ℤ)) := by
    omega
  have hsub_real : (((x j - u j : ℤ) : ℝ)) = -(((u j - x j : ℤ) : ℝ)) := by
    rw [hsub_int, Int.cast_neg]
  have hscaled :
      cBar j * (((u j - x j : ℤ) : ℝ)) ≤ zBar - zUnder := by
    rw [hsub_real] at hobj_le_pivot
    linarith
  have hdiv : (((u j - x j : ℤ) : ℝ)) ≤ (zBar - zUnder) / cBar j := by
    exact (le_div_iff₀ hcj_pos).2 (by simpa [mul_comm] using hscaled)
  have hslack_le_ceil_real :
      (((u j - x j : ℤ) : ℝ)) ≤ Int.ceil ((zBar - zUnder) / cBar j) := by
    exact hdiv.trans (Int.le_ceil _)
  have hslack_le_ceil :
      (u j - x j : ℤ) ≤ Int.ceil ((zBar - zUnder) / cBar j) := by
    exact_mod_cast hslack_le_ceil_real
  -- Rearranging the slack inequality gives the stated lower bound on `x j`.
  omega

/-- the bounded reduced-cost problem. In any optimal solution of the bounded pure integer program, every nonbasic
variable indexed by `N0` with nonzero reduced cost satisfies the displayed floor upper bound, and
every nonbasic variable indexed by `Nu` with nonzero reduced cost satisfies the displayed ceiling
lower bound. -/
theorem variableBounds
    (N0 Nu : Finset ι)
    (u : ι → ℤ)
    (zBar zUnder : ℝ)
    (cBar : ι → ℝ)
    (x : ι → ℤ)
    (hopt : optimalSolution N0 Nu u zBar cBar x)
    (hLower : hasLowerBound N0 Nu u zBar zUnder cBar)
    (hdisj : Disjoint N0 Nu)
    (hN0 : ∀ j ∈ N0, cBar j ≤ 0)
    (hNu : ∀ j ∈ Nu, 0 ≤ cBar j) :
    (∀ {j : ι}, j ∈ N0 → cBar j ≠ 0 →
      x j ≤ Int.floor ((zBar - zUnder) / (-cBar j))) ∧
      ∀ {j : ι}, j ∈ Nu → cBar j ≠ 0 →
        u j - Int.ceil ((zBar - zUnder) / cBar j) ≤ x j := by
  constructor
  · intro j hj hcj
    exact nonbasicAtZeroVariableBound
      N0 Nu u zBar zUnder cBar x hopt hLower hdisj hN0 hNu hj hcj
  · intro j hj hcj
    exact nonbasicAtUpperVariableBound
      N0 Nu u zBar zUnder cBar x hopt hLower hdisj hN0 hNu hj hcj

end ReducedCostBounds
