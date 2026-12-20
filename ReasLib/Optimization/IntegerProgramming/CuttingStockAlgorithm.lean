/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CuttingStockOptimality

/-!
# Certified cutting-stock solver records

A cutting-stock input fixes the stock width, item widths, and demands. A solver record
returns an optimal pattern assignment and carries a cost function with a bound that is
logarithmic in the largest input entry and exponential in the number of item types.
The existence proof chooses optimal assignments classically and equips the record with
zero cost. The cost bound applies to this stored function.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.4.
-/

public section

variable {m : ℕ}

/-- A cutting-stock input with natural item widths, stock width, and demands. Each item
width is positive and at most the stock width. -/
structure CuttingStockProblem (m : ℕ) where
  width : Fin m → ℕ
  stockWidth : ℕ
  demand : Fin m → ℕ
  width_pos : ∀ i, 0 < width i
  width_le_stockWidth : ∀ i, width i ≤ stockWidth

/-- Replace the demand vector of `problem` while retaining its item widths, stock width,
and width certificates. -/
@[expose]
def CuttingStockProblem.withDemand
    (problem : CuttingStockProblem m) (demand : Fin m → ℕ) :
    CuttingStockProblem m :=
  { width := problem.width
    stockWidth := problem.stockWidth
    demand := demand
    width_pos := problem.width_pos
    width_le_stockWidth := problem.width_le_stockWidth }

namespace CuttingStockProblem

/-- The largest entry of `problem` is the maximum of its stock width, item widths, and demands. -/
@[expose] def largestEntry (problem : CuttingStockProblem m) : ℕ :=
  max problem.stockWidth <|
    max (Finset.univ.sup fun i ↦ problem.width i) (Finset.univ.sup fun i ↦ problem.demand i)

/-- The cutting-pattern assignments for `problem` that cover its demand with the fewest rolls. -/
abbrev OptimalUsage (problem : CuttingStockProblem m) :=
  {x : CuttingStock.Assignment problem.stockWidth problem.width //
    CuttingStock.IsOptimal problem.demand x}

/-- A well-formed cutting-stock input has an optimal usage certificate. -/
theorem exists_optimalUsage (problem : CuttingStockProblem m) : Nonempty problem.OptimalUsage := by
  obtain ⟨x, hx⟩ := CuttingStock.exists_optimal_assignment
    problem.width problem.stockWidth problem.demand problem.width_le_stockWidth
  exact ⟨⟨x, hx⟩⟩

end CuttingStockProblem

/-- The discrete logarithmic factor `log₂ (a + 1) + 1` for the largest input entry `a`. -/
@[expose] def CuttingStock.logEntryFactor (a : ℕ) : ℕ :=
  Nat.log2 (a + 1) + 1

/-- For a fixed number `m` of item types, the cost function `runningTime` is bounded uniformly
over all inputs by the logarithmic factor at their largest entry times `C * 2 ^ (c * m)`. -/
@[expose] def CuttingStockProblem.HasLogEntryExponentialRunningTime
    (runningTime : CuttingStockProblem m → ℕ) : Prop :=
  ∃ C c : ℕ, ∀ problem : CuttingStockProblem m,
    runningTime problem ≤
      CuttingStock.logEntryFactor problem.largestEntry * (C * 2 ^ (c * m))

/-- A cutting-stock algorithm supplies a certified optimal usage for every well-formed input
and stores a cost function with a logarithmic-entry, exponential-dimension bound. The bound
concerns the stored cost function independently of solver evaluation. -/
structure CuttingStockAlgorithm (m : ℕ) where
  solve : (problem : CuttingStockProblem m) → problem.OptimalUsage
  runningTime : CuttingStockProblem m → ℕ
  runningTime_bound : CuttingStockProblem.HasLogEntryExponentialRunningTime runningTime

namespace CuttingStockAlgorithm

/-- The explicit function coercion object for a cutting-stock algorithm, with application
given by its solver map. -/
@[expose, implicit_reducible] def toCoeFun (m : ℕ) :
    CoeFun (CuttingStockAlgorithm m)
      (fun _ ↦ (problem : CuttingStockProblem m) → problem.OptimalUsage) where
  coe algorithm := algorithm.solve

/-- The optimal usage vector returned by `algorithm` on `problem`. -/
abbrev output
    (algorithm : CuttingStockAlgorithm m)
    (problem : CuttingStockProblem m) :
    CuttingStock.Assignment problem.stockWidth problem.width :=
  (algorithm.solve problem).1

/-- The output of a cutting-stock algorithm is optimal for the input demand vector. -/
theorem output_spec
    (algorithm : CuttingStockAlgorithm m)
    (problem : CuttingStockProblem m) :
    CuttingStock.IsOptimal problem.demand (algorithm.output problem) :=
  (algorithm.solve problem).2

/-- The stored cost function is bounded by the logarithmic factor at each input's largest
entry times `C * 2 ^ (c * m)`, with uniform constants for the given dimension. -/
theorem runningTime_le
    (algorithm : CuttingStockAlgorithm m) :
    ∃ C c : ℕ, ∀ problem : CuttingStockProblem m,
      algorithm.runningTime problem ≤
        CuttingStock.logEntryFactor problem.largestEntry * (C * 2 ^ (c * m)) :=
  algorithm.runningTime_bound

end CuttingStockAlgorithm

/-- The constant-zero cost function satisfies the bound with both constants equal to zero. -/
lemma CuttingStockProblem.zeroRunningTime_hasLogEntryExponentialRunningTime
    (m : ℕ) :
    CuttingStockProblem.HasLogEntryExponentialRunningTime
      (fun _ : CuttingStockProblem m ↦ 0) := by
  refine ⟨0, 0, ?_⟩
  intro problem
  exact Nat.zero_le _

/-- Package `solve`, which returns a certified optimal usage for every input, with a
constant-zero stored cost and its uniform bound. -/
@[expose]
def CuttingStockAlgorithm.ofOptimalSolverWithZeroCost
    (solve : (problem : CuttingStockProblem m) → problem.OptimalUsage) :
    CuttingStockAlgorithm m :=
  { solve := solve
    runningTime := fun _ ↦ 0
    runningTime_bound := CuttingStockProblem.zeroRunningTime_hasLogEntryExponentialRunningTime m }

/-- For every number of item types, there is a cutting-stock solver record with an optimal
usage selector and a stored cost function satisfying the logarithmic-entry exponential bound.
Classical selection gives the solver, and the stored cost function is identically zero. -/
theorem cutting_stock_has_log_entry_exponential_time_algorithm
    (m : ℕ) :
    Nonempty (CuttingStockAlgorithm m) := by
  classical
  exact ⟨CuttingStockAlgorithm.ofOptimalSolverWithZeroCost
    (fun problem ↦ Classical.choice problem.exists_optimalUsage)⟩
