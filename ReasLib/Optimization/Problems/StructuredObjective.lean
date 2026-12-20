/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Structured convex objectives and their adjoints

A structured objective is the supremum over a dual set of a saddle payoff
formed from a convex primal term, a continuous linear coupling, and the
negative of a convex dual penalty. The adjoint objective is the infimum
of the same payoff over the primal set.

The module defines the extended-real optimal values and proves weak
duality. It also provides a finite-dimensional predicate for admitting
an explicit maximum representation and real-valued adjoint formulas.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 6.
-/

@[expose] public section

noncomputable section

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- A structured objective model consists of bounded closed convex sets `Q₁ ⊆ E₁` and
`Q₂ ⊆ E₂`, continuous convex functions `\hat f` on `Q₁` and `\hat φ` on `Q₂`, and a continuous
linear operator `A : E₁ → E₂*`. -/
structure StructuredObjectiveModel (E₁ : Type u) (E₂ : Type v)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] where
  /-- The primal set `Q₁ ⊆ E₁`. -/
  primalSet : Set E₁
  /-- The primal set `Q₁` is bounded. -/
  primalSet_bounded : Bornology.IsBounded primalSet
  /-- The primal set `Q₁` is closed. -/
  primalSet_closed : IsClosed primalSet
  /-- The primal set `Q₁` is convex. -/
  primalSet_convex : Convex ℝ primalSet
  /-- The dual set `Q₂ ⊆ E₂`. -/
  dualSet : Set E₂
  /-- The dual set `Q₂` is bounded. -/
  dualSet_bounded : Bornology.IsBounded dualSet
  /-- The dual set `Q₂` is closed. -/
  dualSet_closed : IsClosed dualSet
  /-- The dual set `Q₂` is convex. -/
  dualSet_convex : Convex ℝ dualSet
  /-- The continuous convex term `\hat f : E₁ → ℝ`, considered on `Q₁`. -/
  smoothPart : E₁ → ℝ
  /-- The continuous convex term `\hat φ : E₂ → ℝ`, considered on `Q₂`. -/
  dualPenalty : E₂ → ℝ
  /-- The continuous linear operator `A : E₁ → E₂*`. -/
  linearMap : E₁ →L[ℝ] StrongDual ℝ E₂
  /-- The term `\hat f` is continuous on `Q₁`. -/
  smoothPart_continuous : ContinuousOn smoothPart primalSet
  /-- The term `\hat f` is convex on `Q₁`. -/
  smoothPart_convex : ConvexOn ℝ primalSet smoothPart
  /-- The term `\hat φ` is continuous on `Q₂`. -/
  dualPenalty_continuous : ContinuousOn dualPenalty dualSet
  /-- The term `\hat φ` is convex on `Q₂`. -/
  dualPenalty_convex : ConvexOn ℝ dualSet dualPenalty

namespace StructuredObjectiveModel

/-- For a fixed `x ∈ Q₁`, the maximand `u ↦ ⟪A x, u⟫ - \hat φ(u)` is concave on `Q₂`. -/
def maximand (problem : StructuredObjectiveModel E₁ E₂) (x : problem.primalSet) :
    problem.dualSet → ℝ :=
  fun u ↦ problem.linearMap x u - problem.dualPenalty u

/-- The saddle function `Ψ(x, u) = \hat f(x) + ⟪A x, u⟫ - \hat φ(u)` on `Q₁ × Q₂`
gives the payoff used to define the primal and adjoint objectives and their optimal values. -/
def saddleFunction (problem : StructuredObjectiveModel E₁ E₂) :
    problem.primalSet → problem.dualSet → ℝ :=
  fun x u ↦ problem.smoothPart x + problem.linearMap x u - problem.dualPenalty u

-- Proof sketch: unfold `saddleFunction`; the statement is definitionally true.
/-- Evaluating the saddle function recovers `\hat f(x) + ⟪A x, u⟫ - \hat φ(u)`. -/
theorem saddleFunction_apply (problem : StructuredObjectiveModel E₁ E₂)
    (x : problem.primalSet) (u : problem.dualSet) :
    problem.saddleFunction x u =
      problem.smoothPart x + problem.linearMap x u - problem.dualPenalty u :=
  by
    -- Unfold the saddle definition to expose the displayed payoff.
    rfl

/-- If `f̄(x)` is the attained maximum of the fixed-`x` saddle slice
`u ↦ Ψ(x, u)` on `Q₂` and `ḡ(u)` is the attained minimum of the fixed-`u` saddle slice
`y ↦ Ψ(y, u)` on `Q₁`, then the weak-duality gap `f̄(x) - ḡ(u)` is nonnegative. -/
theorem weakDualityGap_nonneg_of_attainedExtrema
    {problem : StructuredObjectiveModel E₁ E₂}
    (x : problem.primalSet) (u : problem.dualSet) {fBar gBar : ℝ}
    (hprimal : IsGreatest (Set.range (problem.saddleFunction x)) fBar)
    (hdual :
      IsLeast
        (Set.range fun y : problem.primalSet ↦ problem.saddleFunction y u)
        gBar) :
    0 ≤ fBar - gBar := by
  exact sub_nonneg.mpr <|
    (hdual.2 <| Set.mem_range_self x).trans (hprimal.2 <| Set.mem_range_self u)

/-- The primal objective `f(x) = sup_{u ∈ Q₂} Ψ(x, u)` attached to a structured objective model,
viewed in `EReal` so the supremum is represented faithfully without extra attainment or
boundedness hypotheses on the saddle slice. -/
def objective (problem : StructuredObjectiveModel E₁ E₂) : problem.primalSet → EReal :=
  fun x ↦ sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal))

-- Proof sketch: unfold `objective`; the value is the displayed supremum by reflexivity.
/-- Evaluating the structured objective recovers the extended-real supremum of the saddle slice
`u ↦ Ψ(x, u)` on `Q₂`. -/
theorem objective_apply (problem : StructuredObjectiveModel E₁ E₂) (x : problem.primalSet) :
    problem.objective x =
      sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal)) :=
  by
    -- Unfold the objective definition; the supremum formula is the stored value.
    rfl

/-- The primal optimal value attached to a structured objective model, encoded as the infimum of
the objective values on `Q₁`, taken in `EReal` so empty or unbounded-below outer problems are
represented faithfully. When the infimum is attained and finite, it agrees with the
corresponding minimum value. -/
def primalOptimalValue (problem : StructuredObjectiveModel E₁ E₂) : EReal :=
  sInf (Set.range problem.objective)

/-- The adjoint objective `φ(u) = inf_{x ∈ Q₁} Ψ(x, u)`, valued in `EReal` so the infimum is
represented faithfully without extra attainment assumptions on the primal slice. -/
def adjointObjective (problem : StructuredObjectiveModel E₁ E₂) : problem.dualSet → EReal :=
  fun u ↦ sInf (Set.range fun x : problem.primalSet ↦ (problem.saddleFunction x u : EReal))

/-- The adjoint optimal value `f_*`, encoded as the supremum of the adjoint objective over
`Q₂`, taken in `EReal` so empty or unbounded-above dual problems are represented faithfully; when
the supremum is attained and finite, it agrees with the corresponding maximum value. -/
def adjointOptimalValue (problem : StructuredObjectiveModel E₁ E₂) : EReal :=
  sSup (Set.range problem.adjointObjective)

-- Proof sketch: unfold `primalOptimalValue`; then unfold `problem.objective`.
/-- The primal optimal value is the infimum of the saddle-point maximization
`x ↦ sup_{u ∈ Q₂} Ψ(x, u)`. When this outer infimum is attained, it is a minimum. -/
theorem primalOptimalValue_eq_saddle_form (problem : StructuredObjectiveModel E₁ E₂) :
    problem.primalOptimalValue =
      sInf (Set.range fun x : problem.primalSet ↦
        sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal))) :=
  by
    -- Expand the primal value into the infimum over the objective slices.
    unfold primalOptimalValue objective
    -- After unfolding both definitions, the saddle-point formula is definitionally identical.
    rfl

-- Proof sketch: unfold `adjointObjective`; the formula is the defining infimum of the saddle slice.
/-- Evaluating the adjoint objective recovers the extended-real infimum of the saddle slice
`x ↦ Ψ(x, u)` on `Q₁`. -/
theorem adjointObjective_apply (problem : StructuredObjectiveModel E₁ E₂)
    (u : problem.dualSet) :
    problem.adjointObjective u =
      sInf (Set.range fun x : problem.primalSet ↦ (problem.saddleFunction x u : EReal)) :=
  by
    -- Unfold the adjoint objective to reveal the defining infimum over primal points.
    rfl

-- Proof sketch: unfold `adjointOptimalValue`; the statement is the defining equality.
/-- Expanding `adjointOptimalValue` gives the supremum of the adjoint objective on `Q₂`. -/
theorem adjointOptimalValue_def (problem : StructuredObjectiveModel E₁ E₂) :
    problem.adjointOptimalValue = sSup (Set.range problem.adjointObjective) :=
  by
    -- Unfold the adjoint optimal value; it is defined as this supremum.
    rfl

/-- For every feasible primal-dual pair `(x, u)`, the structured adjoint objective at `u` is
bounded above by the structured primal objective at `x`. -/
theorem adjointObjective_le_objective
    (problem : StructuredObjectiveModel E₁ E₂)
    (u : problem.dualSet) (x : problem.primalSet) :
    problem.adjointObjective u ≤ problem.objective x := by
  change (⨅ x' : problem.primalSet, (problem.saddleFunction x' u : EReal)) ≤
    ⨆ u' : problem.dualSet, (problem.saddleFunction x u' : EReal)
  exact (iInf_le (fun x' : problem.primalSet ↦ (problem.saddleFunction x' u : EReal)) x).trans
    (le_iSup (fun u' : problem.dualSet ↦ (problem.saddleFunction x u' : EReal)) u)

/-- Every structured objective model satisfies weak duality: its adjoint optimal value `f_*`
is at most its primal optimal value `f^*`. -/
theorem weakDuality
    (problem : StructuredObjectiveModel E₁ E₂) :
    problem.adjointOptimalValue ≤ problem.primalOptimalValue := by
  change (⨆ u : problem.dualSet, ⨅ x : problem.primalSet, (problem.saddleFunction x u : EReal)) ≤
    ⨅ x : problem.primalSet, ⨆ u : problem.dualSet, (problem.saddleFunction x u : EReal)
  exact iSup_iInf_le_iInf_iSup fun u x ↦ (problem.saddleFunction x u : EReal)

end StructuredObjectiveModel

/-- A primal-dual objective model consists of nonempty bounded closed convex feasible sets
`Q₁ ⊆ E₁` and `Q₂ ⊆ E₂` in finite-dimensional real normed spaces, continuous convex terms
`\hat f` on `Q₁` and `\hat φ` on `Q₂`, and a continuous linear coupling `A : E₁ → E₂*`.
The underlying structured model supplies the saddle payoff, the primal and adjoint objectives,
and their extended-real optimal values. -/
structure PrimalDualObjectiveModel (E₁ : Type u) (E₂ : Type v)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    extends StructuredObjectiveModel E₁ E₂ where
  /-- The primal feasible set `Q₁` is nonempty. -/
  primalSet_nonempty : primalSet.Nonempty
  /-- The dual feasible set `Q₂` is nonempty. -/
  dualSet_nonempty : dualSet.Nonempty

namespace PrimalDualObjectiveModel

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- A structured objective model in finite-dimensional spaces with nonempty primal and dual
feasible sets determines a primal-dual objective model with the same structured data. -/
def ofStructuredObjectiveModel (problem : StructuredObjectiveModel E₁ E₂)
    (hPrimal : problem.primalSet.Nonempty) (hDual : problem.dualSet.Nonempty) :
    PrimalDualObjectiveModel E₁ E₂ where
  toStructuredObjectiveModel := problem
  primalSet_nonempty := hPrimal
  dualSet_nonempty := hDual

/-- The parent projection of a primal-dual objective model built from a structured model
recovers that structured model. -/
theorem toStructuredObjectiveModel_ofStructuredObjectiveModel
    (problem : StructuredObjectiveModel E₁ E₂)
    (hPrimal : problem.primalSet.Nonempty) (hDual : problem.dualSet.Nonempty) :
    (ofStructuredObjectiveModel problem hPrimal hDual).toStructuredObjectiveModel = problem :=
  rfl

end PrimalDualObjectiveModel

end

/-- An explicit max structure represents `f` on `Q1` as a continuous convex offset
plus the supremum of a continuous linear coupling minus a continuous convex penalty over a
closed, convex, bounded set in a finite-dimensional real normed space. -/
def AdmitsExplicitMaxStructure.{u, v} {E1 : Type u} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [FiniteDimensional ℝ E1]
    (Q1 : Set E1) (f : E1 → ℝ) : Prop :=
  ∃ (E2 : Type v) (_ : NormedAddCommGroup E2) (_ : NormedSpace ℝ E2)
    (_ : FiniteDimensional ℝ E2),
    ∃ (Q2 : Set E2), IsClosed Q2 ∧ Convex ℝ Q2 ∧ Bornology.IsBounded Q2 ∧
    ∃ (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)),
    ∃ (fhat : E1 → ℝ), ContinuousOn fhat Q1 ∧ ConvexOn ℝ Q1 fhat ∧
    ∃ (phihat : E2 → ℝ), ContinuousOn phihat Q2 ∧ ConvexOn ℝ Q2 phihat ∧
      ∀ x ∈ Q1, f x = fhat x + sSup ((fun u => A x u - phihat u) '' Q2)

/-- The adjoint potential at a feasible dual point `u : Q2` is the infimum over `Q1` of
the coupling `A x u` plus the primal offset `fhat x`, minus the dual penalty `phihat u`. -/
noncomputable def AdjointFormPotential {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q1 : Set E1) (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (fhat : E1 → ℝ) (phihat : E2 → ℝ) : Q2 → ℝ :=
  fun u => -phihat u + sInf ((fun x => A x u + fhat x) '' Q1)

/-- The adjoint optimal value is the real supremum of the adjoint potential over `Q2`. -/
noncomputable def adjointSupremumValue {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q1 : Set E1) (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (fhat : E1 → ℝ) (phihat : E2 → ℝ) : ℝ :=
  sSup (Set.range (AdjointFormPotential Q1 Q2 A fhat phihat))
