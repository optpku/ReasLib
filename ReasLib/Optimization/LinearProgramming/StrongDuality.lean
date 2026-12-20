/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Normality
public import ReasLib.Optimization.LinearProgramming.PerturbationAdjoint
import ReasLib.Analysis.Convex.Polyhedral.Epigraph

/-!
# Strong duality for linear programming

For a proper polyhedral linear programming perturbation bifunction, the primal
infimum and the adjoint supremum at zero perturbation agree unless both programs
are infeasible. In that exceptional case the primal infimum is positive infinity
and the dual supremum is negative infinity. The proof uses normality to identify
the primal value with its closure at zero, which conjugacy identifies with the
dual value.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 30.
-/

namespace LinearProgramming

/-- For a proper polyhedral linear programming perturbation bifunction, the primal
infimum at zero equals the adjoint supremum at zero unless the primal value is positive
infinity and the dual value is negative infinity. -/
public theorem perturbation_values_eq_or_inconsistent {m n : ℕ}
    (c : Fin n → ℝ) (b : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hPoly : PolyhedralConvexBifunction (perturbationBifunction c b A))
    (hProper : ProperConvexBifunction (perturbationBifunction c b A)) :
    let p := convexProgramAssociatedWith (perturbationBifunction c b A)
    let q := concaveProgramAssociatedWith
      (adjointOfConvexBifunctionAsConcave ⟨perturbationBifunction c b A, hPoly.1⟩)
    p 0 = q 0 ∨ (p 0 = ⊤ ∧ q 0 = ⊥) := by
  intro p q
  let f := perturbationBifunction c b A
  have hClosed : ClosedConvexBifunction f :=
    ⟨hPoly.1, hPoly.2.closed_of_proper
      (ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex _ hProper.2)⟩
  let F : {f : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction f} := ⟨f, hClosed⟩
  by_cases hBad : p 0 = ⊤ ∧ q 0 = ⊥
  · exact Or.inr hBad
  · have hNormal : convexFunctionClosure p 0 = p 0 := by
      by_cases hPrimal : p 0 = ⊤
      · have hDual : q 0 ≠ ⊥ := fun h => hBad ⟨hPrimal, h⟩
        have hPolyAdj := ((Bifunction.adjoint_biadjoint_properties (F := f)).1 hPoly.1).2.2.2.2.2 hPoly
        exact (Rockafellar.normality_of_dualPolyhedralOrBounded F hProper
          (Or.inl ⟨hPolyAdj, hDual⟩)).1
      · exact (Bifunction.normality_of_primalPolyhedralOrBounded F hProper
          (Or.inl ⟨hPoly, hPrimal⟩)).1
    have hConj := (Bifunction.objectiveSection_conjugacies ⟨f, hPoly.1⟩).2.1
    have hZero : convexFunctionClosure p 0 = q 0 := by
      have h := congrArg Neg.neg (congrFun hConj 0)
      simpa only [p, q, f, adjointOfConvexBifunctionAsConcave,
        concaveProgramAssociatedWith, ERealConvex.concaveConjugate_zero, sSup_range, neg_neg]
        using h.symm
    exact Or.inl (hNormal.symm.trans hZero)

end LinearProgramming
