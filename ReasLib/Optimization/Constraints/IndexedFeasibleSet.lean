/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Indexed feasible sets and active constraints

An indexed constraint family defines a feasible set by setting the equality
constraints to zero and requiring the inequalities to be nonnegative. The
active indices are the equality indices and the tight inequality indices.

Affine equalities and concave inequalities give a convex feasible set. With
linear equalities and concave inequalities, a feasible local minimizer of a
globally convex objective is a global minimizer on that set.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 8.
-/

@[expose] public section

namespace ReasLib.Optimization.Constraints

variable {ι X : Type*}

/-- Points satisfying the equalities indexed by `E` and the nonnegativity constraints indexed
by `I`. -/
def indexedFeasibleSet (E I : Set ι) (constraint : ι → X → ℝ) : Set X :=
  {x | (∀ i ∈ E, constraint i x = 0) ∧ ∀ i ∈ I, 0 ≤ constraint i x}

/-- All equality indices and the inequality indices that are tight at the point. -/
def activeConstraintIndices (E I : Set ι) (constraint : ι → X → ℝ) (x : X) : Set ι :=
  E ∪ {i ∈ I | constraint i x = 0}

/-- An index is active at a point exactly when it is an equality index or an inequality index
whose constraint value at that point is zero. -/
theorem mem_activeConstraintIndices_iff
    (E I : Set ι) (constraint : ι → X → ℝ) (x : X) (i : ι) :
    i ∈ activeConstraintIndices E I constraint x ↔
      i ∈ E ∨ (i ∈ I ∧ constraint i x = 0) :=
  Iff.rfl

/-- At a feasible point, a constraint is inactive precisely when it is an inequality with
positive slack, provided equality and inequality indices partition the index set. -/
theorem not_mem_activeConstraintIndices_iff
    {E I : Set ι} {constraint : ι → X → ℝ} {x : X} (hx : x ∈ indexedFeasibleSet E I constraint)
    (hcover : E ∪ I = Set.univ) (hdisjoint : Disjoint E I) (i : ι) :
    i ∉ activeConstraintIndices E I constraint x ↔ i ∈ I ∧ 0 < constraint i x := by
  change ¬ (i ∈ E ∨ (i ∈ I ∧ constraint i x = 0)) ↔ _
  constructor
  · intro hinactive
    have hi : i ∈ E ∪ I := hcover ▸ Set.mem_univ i
    have hiI : i ∈ I := hi.resolve_left (fun he ↦ hinactive (Or.inl he))
    have hne : constraint i x ≠ 0 := fun hzero ↦ hinactive (Or.inr ⟨hiI, hzero⟩)
    exact ⟨hiI, lt_of_le_of_ne (hx.2 i hiI) hne.symm⟩
  · rintro ⟨hiI, hpos⟩ (he | ⟨_, hzero⟩)
    · exact Set.disjoint_left.mp hdisjoint he hiI
    · exact hpos.ne' hzero

variable [AddCommGroup X] [Module ℝ X]

/-- The feasible set is convex if all equality constraints are affine and all
inequality constraints are concave. -/
theorem convex_indexedFeasibleSet_of_affine_of_concave
    (E I : Set ι) (constraint : ι → X → ℝ)
    (h_eq : ∀ i ∈ E, ∃ c : X →ᵃ[ℝ] ℝ, constraint i = c)
    (h_ineq : ∀ i ∈ I, ConcaveOn ℝ Set.univ (constraint i)) :
    Convex ℝ (indexedFeasibleSet E I constraint) := by
  let eqSet : ι → Set X := fun i ↦ constraint i ⁻¹' ({0} : Set ℝ)
  let ineqSet : ι → Set X := fun i ↦ {x | 0 ≤ constraint i x}
  have h_eqSet : ∀ i, ∀ hi : i ∈ E, Convex ℝ (eqSet i) := by
    intro i hi
    rcases h_eq i hi with ⟨c, hc⟩
    simpa [eqSet, hc] using
      (convex_singleton (0 : ℝ)).affine_preimage c
  have h_ineqSet : ∀ i, ∀ hi : i ∈ I, Convex ℝ (ineqSet i) := by
    intro i hi
    simpa [ineqSet] using (h_ineq i hi).convex_ge (0 : ℝ)
  have h_eqInter : Convex ℝ (⋂ i ∈ E, eqSet i) :=
    convex_iInter₂ h_eqSet
  have h_ineqInter : Convex ℝ (⋂ i ∈ I, ineqSet i) :=
    convex_iInter₂ h_ineqSet
  have h_feasibleSet :
      indexedFeasibleSet E I constraint = (⋂ i ∈ E, eqSet i) ∩ ⋂ i ∈ I, ineqSet i := by
    ext x
    simp [indexedFeasibleSet, eqSet, ineqSet]
  simpa [h_feasibleSet] using h_eqInter.inter h_ineqInter

/-- A globally convex objective is convex on the feasible set of affine equalities and
concave inequalities. -/
theorem convexOn_indexedFeasibleSet_of_affine_of_concave
    (E I : Set ι) (constraint : ι → X → ℝ)
    (objective : X → ℝ) (h_objective : ConvexOn ℝ Set.univ objective)
    (h_eq : ∀ i ∈ E, ∃ c : X →ᵃ[ℝ] ℝ, constraint i = c)
    (h_ineq : ∀ i ∈ I, ConcaveOn ℝ Set.univ (constraint i)) :
    ConvexOn ℝ (indexedFeasibleSet E I constraint) objective := by
  exact h_objective.subset (by simp) <|
    convex_indexedFeasibleSet_of_affine_of_concave E I constraint h_eq h_ineq

/-- The indexed feasible set is convex when each equality constraint is linear and each
inequality constraint is concave on the whole space. -/
theorem convex_indexedFeasibleSet_of_linear_of_concave
    (E I : Set ι) (constraint : ι → X → ℝ)
    (h_eq : ∀ i ∈ E, ∃ c : X →ₗ[ℝ] ℝ, constraint i = c)
    (h_ineq : ∀ i ∈ I, ConcaveOn ℝ Set.univ (constraint i)) :
    Convex ℝ (indexedFeasibleSet E I constraint) := by
  refine convex_indexedFeasibleSet_of_affine_of_concave E I constraint ?_ h_ineq
  intro i hi
  rcases h_eq i hi with ⟨c, hc⟩
  exact ⟨c.toAffineMap, hc.trans (LinearMap.coe_toAffineMap c).symm⟩

/-- A feasible local minimizer of a globally convex objective is a global minimizer on the
indexed feasible set when the equality constraints are linear and the inequality constraints
are concave on the whole space. -/
theorem isMinOn_indexedFeasibleSet_of_linear_of_concave
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (E I : Set ι) (constraint : ι → X → ℝ) (objective : X → ℝ) (x : X)
    (h_objective : ConvexOn ℝ Set.univ objective)
    (h_eq : ∀ i ∈ E, ∃ c : X →ₗ[ℝ] ℝ, constraint i = c)
    (h_ineq : ∀ i ∈ I, ConcaveOn ℝ Set.univ (constraint i))
    (hx : x ∈ indexedFeasibleSet E I constraint)
    (h_localMin : IsLocalMinOn objective (indexedFeasibleSet E I constraint) x) :
    IsMinOn objective (indexedFeasibleSet E I constraint) x :=
  IsMinOn.of_isLocalMinOn_of_convexOn hx h_localMin <|
    h_objective.subset (by simp) <|
      convex_indexedFeasibleSet_of_linear_of_concave E I constraint h_eq h_ineq

end ReasLib.Optimization.Constraints
