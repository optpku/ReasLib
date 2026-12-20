/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.LinearAlgebra.Matrix.PentagonGram
public import ReasLib.Optimization.MaxCut.CompleteGraph
import ReasLib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A semidefinite lower bound for the five-cycle

The pentagon Gram matrix is positive semidefinite with unit diagonal, so it
is feasible for the Goemans–Williamson relaxation of the unit-weight
five-cycle. Each of the five edges contributes `(5 + √5) / 8`, giving an
attained objective value and hence a lower bound of `5 (5 + √5) / 8`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Chapter 10.
-/

public section

namespace SimpleGraph.GoemansWilliamson

/-- Each five-cycle edge has the same symmetric Goemans–Williamson objective term
`(5 + √5) / 8` for the pentagon Gram matrix. -/
private lemma pentagonGram_edgeTerm {i j : Fin 5} (h : (cycleGraph 5).Adj i j) :
    ((2 : ℝ) - Matrix.pentagonGram i j - Matrix.pentagonGram j i) / 4 =
      (5 + Real.sqrt 5) / 8 := by
  -- Normalize both oriented witness entries along the edge, then simplify the scalar expression.
  rw [Matrix.pentagonGram_apply_of_cycleGraph_adj h,
    Matrix.pentagonGram_apply_of_cycleGraph_adj h.symm]
  ring

/-- The edge finset of the five-cycle has cardinality five. -/
private lemma cycleFive_edgeFinset_card :
    ((cycleGraph 5 : SimpleGraph (Fin 5)).edgeFinset).card = 5 := by
  simpa only [SimpleGraph.edgeFinset_card] using
    (SimpleGraph.cycleGraph_card_edgeSet (n := 5) (by norm_num))

/-- The pentagon Gram matrix is positive semidefinite with unit diagonal, hence
feasible for the Goemans–Williamson relaxation. -/
theorem pentagonGram_feasible :
    goemans_williamson_feasible Matrix.pentagonGram := by
  -- The Gram factorization gives positive semidefiniteness.
  refine goemans_williamson_feasible.mk ?_ ?_
  · rw [Matrix.pentagonGram_eq_gram]
    exact Matrix.posSemidef_gram ℝ Matrix.pentagonVectors
  · intro v
    -- The diagonal entries are visibly `1` in the explicit matrix literal.
    fin_cases v <;> rfl

/-- The Goemans–Williamson objective of the unit-weight five-cycle at the pentagon
Gram matrix is `5 (5 + √5) / 8`. -/
theorem objective_cycleFive_pentagonGram :
    goemans_williamson_objective (SimpleGraph.cycleGraph 5) (completeGraphUnitWeight 5)
      Matrix.pentagonGram = 5 * (5 + Real.sqrt 5) / 8 := by
  have hEdges :
      @SimpleGraph.edgeFinset (Fin 5) (SimpleGraph.cycleGraph 5)
        (@SimpleGraph.fintypeEdgeSet (Fin 5) (SimpleGraph.cycleGraph 5) inferInstance
          (Classical.decRel (SimpleGraph.cycleGraph 5).Adj)) =
        (SimpleGraph.cycleGraph 5).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  -- Rewrite the objective as an edge sum and evaluate each summand by adjacency.
  rw [goemans_williamson_objective_eq_sum, hEdges]
  calc
    Finset.sum (SimpleGraph.cycleGraph 5).edgeFinset
        (fun e ↦
          completeGraphUnitWeight 5 e *
            Sym2.lift
              ⟨fun u v : Fin 5 ↦
                  ((2 : ℝ) - Matrix.pentagonGram u v - Matrix.pentagonGram v u) / 4,
                by
                  intro u v
                  ring⟩
              e) =
        Finset.sum (SimpleGraph.cycleGraph 5).edgeFinset (fun _ ↦ (5 + Real.sqrt 5) / 8) := by
          refine Finset.sum_congr rfl ?_
          intro e he
          obtain ⟨p, rfl⟩ := Sym2.mk_surjective e
          rcases p with ⟨u, v⟩
          -- Turn edge membership into adjacency, then apply the constant edge-term formula.
          have hadj : (SimpleGraph.cycleGraph 5).Adj u v := by
            simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
          simpa [Sym2.lift_mk, completeGraphUnitWeight_apply] using
            pentagonGram_edgeTerm hadj
    _ = (((SimpleGraph.cycleGraph 5).edgeFinset).card : ℝ) * ((5 + Real.sqrt 5) / 8) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = 5 * (5 + Real.sqrt 5) / 8 := by
      rw [cycleFive_edgeFinset_card]
      ring

/-- The pentagon Gram matrix attains `5 (5 + √5) / 8` in the Goemans–Williamson
relaxation of the unit-weight five-cycle. -/
theorem cycleFive_pentagonValue_mem :
    5 * (5 + Real.sqrt 5) / 8 ∈
      goemans_williamson_objective_values (SimpleGraph.cycleGraph 5) (completeGraphUnitWeight 5) := by
  exact (mem_goemans_williamson_objective_values_iff (SimpleGraph.cycleGraph 5)).2
    ⟨Matrix.pentagonGram, pentagonGram_feasible, objective_cycleFive_pentagonGram⟩

/-- The Goemans–Williamson semidefinite relaxation of Max-Cut on the unit-weight
five-cycle has value at least `5 (5 + √5) / 8`. -/
theorem cycleFive_value_lower_bound :
    5 * (5 + Real.sqrt 5) / 8 ≤
      goemans_williamson_value (SimpleGraph.cycleGraph 5) (completeGraphUnitWeight 5) := by
  -- Pass from the explicit attained value to the supremum that defines the relaxation value.
  rw [goemans_williamson_value_eq_sSup]
  exact
    le_csSup
      (goemansWilliamsonObjectiveValues_bddAbove (SimpleGraph.cycleGraph 5) (completeGraphUnitWeight 5))
      cycleFive_pentagonValue_mem

end SimpleGraph.GoemansWilliamson
