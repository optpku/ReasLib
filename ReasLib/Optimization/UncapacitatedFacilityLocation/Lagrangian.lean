/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.UncapacitatedFacilityLocation.Relaxation
public import ReasLib.Optimization.LagrangianFacilityLocation
import ReasLib.Optimization.LinearProgramming.PolyhedralLagrangian
import ReasLib.Data.EReal.RealBounds
import ReasLib.Optimization.IntegerProgramming.IntegerHull
import ReasLib.Optimization.IntegerProgramming.ZeroOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lagrangian relaxation of facility location

The continuous relaxation dualizes the customer assignment equations and retains the
nonnegativity, linking, and opening bounds. For fixed multipliers the maximization
separates by facility. Its value is the sum of the positive parts of the reduced
facility profits plus the sum of the assignment multipliers.

Taking the infimum over multipliers gives the LP relaxation value. The equality is
stated in `WithBot ℝ` so it also covers an infeasible LP.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 8.1.1.
-/

open scoped BigOperators Matrix

@[expose] public section

open LinearProgramming

namespace UncapacitatedFacilityLocation.Relaxation

variable {m n : ℕ}

/-- The feasible set of the Lagrangian relaxation obtained by dropping the assignment equations
`∑_j x_ij = 1` and keeping the remaining linear constraints. -/
def lagrangianFeasibleSet
    : Set ((Fin m → Fin n → ℝ) × (Fin n → ℝ)) :=
  {xy |
    (∀ i j, 0 ≤ xy.1 i j) ∧
      (∀ i j, xy.1 i j ≤ xy.2 j) ∧
      (∀ j, 0 ≤ xy.2 j) ∧
      (∀ j, xy.2 j ≤ 1)}

/-- Membership in `lagrangianFeasibleSet` means exactly that the
remaining nonnegativity, linking, and bound constraints of the LP relaxation hold after dropping
the assignment equations. -/
theorem mem_lagrangianFeasibleSet_iff
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)} :
    xy ∈ lagrangianFeasibleSet ↔
      (∀ i j, 0 ≤ xy.1 i j) ∧
        (∀ i j, xy.1 i j ≤ xy.2 j) ∧
        (∀ j, 0 ≤ xy.2 j) ∧
        (∀ j, xy.2 j ≤ 1) :=
  Iff.rfl

/-- Every LP-feasible point remains feasible after dropping the assignment equations. -/
theorem mem_lagrangianFeasibleSet_of_mem_lp
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)}
    (hxy : xy ∈ lpFeasibleSet) :
    xy ∈ lagrangianFeasibleSet := by
  exact ⟨hxy.2.1, hxy.2.2.1, hxy.2.2.2.1, hxy.2.2.2.2⟩

/-- For a real assignment multiplier, the continuous Lagrangian relaxation value is the real
supremum of the penalized objective over the relaxation feasible set. -/
noncomputable def lagrangianValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ) : ℝ :=
  sSup
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1) ''
      lagrangianFeasibleSet)

/-- The real Lagrangian relaxation value is the supremum of the penalized facility objective over
the feasible points obtained by dropping the assignment equations. -/
theorem lagrangianValue_eq_sSup
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ) :
    lagrangianValue c f lam =
      sSup
        ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
            facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1) ''
          lagrangianFeasibleSet) :=
  rfl

/-- The Lagrangian dual value is the infimum in `WithBot ℝ` of the coerced continuous relaxation
values over all real assignment multiplier vectors. -/
noncomputable def lagrangianDualValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : WithBot ℝ :=
  sInf
    (Set.range fun lam : Fin m → ℝ ↦
      ((lagrangianValue c f lam : ℝ) : WithBot ℝ))

/-- The bottom-valued Lagrangian dual is the infimum of the coerced relaxation values over all
real assignment multiplier vectors. -/
theorem lagrangianDualValue_eq_sInf
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    lagrangianDualValue c f =
      sInf
        (Set.range fun lam : Fin m → ℝ ↦
          ((lagrangianValue c f lam : ℝ) :
            WithBot ℝ)) :=
  rfl

/-- The LP relaxation value is the supremum in `WithBot ℝ` of the coerced profits over the
LP-feasible pairs. The empty objective image has supremum bottom. -/
noncomputable def lpValueWithBot
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : WithBot ℝ :=
  sSup
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        ((objective c f xy : ℝ) : WithBot ℝ)) ''
      lpFeasibleSet)

/-- `lpValueWithBot c f` unfolds to the supremum of the LP objective
over `lpFeasibleSet`. -/
theorem lpValueWithBot_eq_sSup
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    lpValueWithBot c f =
      sSup
        ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
            ((objective c f xy : ℝ) : WithBot ℝ)) ''
          lpFeasibleSet) :=
  rfl

/-- The flattened ambient space storing assignment variables
`y_ij` and opening variables `x_j` on a single sum type. -/
abbrev FlatVar (m n : ℕ) := (Fin m × Fin n) ⊕ Fin n

/-- The split rows encoding `∑_j y_ij = 1` as the pair of
inequalities `∑_j y_ij ≤ 1` and `-∑_j y_ij ≤ -1`. -/
abbrev SplitRow (m : ℕ) := Fin m ⊕ Fin m

/-- The easy-block rows encoding linking inequalities `y_ij ≤ x_j`
and upper bounds `x_j ≤ 1`. -/
abbrev EasyBlockRow (m n : ℕ) := (Fin m × Fin n) ⊕ Fin n

/-- Flatten a pair `(y, x)` into the sum-type ambient space used by
the generic model. -/
def flatten
    (xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)) :
    FlatVar m n → ℝ :=
  fun z ↦
    match z with
    | Sum.inl ij => xy.1 ij.1 ij.2
    | Sum.inr j => xy.2 j

/-- Unflatten a sum-type point back into assignment and opening
coordinates. -/
def unflatten
    (v : FlatVar m n → ℝ) :
    (Fin m → Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i j ↦ v (Sum.inl (i, j)), fun j ↦ v (Sum.inr j))

/-- The flattened objective vector with coefficients `c_ij` on the
assignment variables and `-f_j` on the opening variables. -/
def flatObjective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    FlatVar m n → ℝ :=
  fun z ↦
    match z with
    | Sum.inl ij => c ij.1 ij.2
    | Sum.inr j => -f j

/-- The split assignment matrix represents each assignment equation by a row for the sum of its
assignment coordinates and a row for the negative sum. -/
def splitAssignmentMatrix :
    Matrix (SplitRow m) (FlatVar m n) ℝ :=
  fun row col ↦
    match row, col with
    | Sum.inl i, Sum.inl (i', _) => if i = i' then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr i, Sum.inl (i', _) => if i = i' then -1 else 0
    | Sum.inr _, Sum.inr _ => 0

/-- The positive and negative assignment rows have right-hand sides `1` and `-1`, respectively. -/
def splitAssignmentRhs : SplitRow m → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- The easy-block matrix encoding `y_ij - x_j ≤ 0` and `x_j ≤ 1`
in flattened coordinates. -/
def easyBlockMatrix :
    Matrix (EasyBlockRow m n) (FlatVar m n) ℝ :=
  fun row col ↦
    match row, col with
    | Sum.inl (i, j), Sum.inl (i', j') => if i = i' ∧ j = j' then 1 else 0
    | Sum.inl (_, j), Sum.inr j' => if j = j' then -1 else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr j, Sum.inr j' => if j = j' then 1 else 0

/-- The linking inequalities have right-hand side zero, and the opening upper bounds have
right-hand side one. -/
def easyBlockRhs : EasyBlockRow m n → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Unflattening after flattening recovers the original pair `(y, x)`. -/
theorem unflatten_flatten
    (xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)) :
    unflatten (m := m) (n := n) (flatten xy) = xy := by
  rcases xy with ⟨y, x⟩
  -- Both components reduce definitionally once the sum-type cases are expanded.
  simp [unflatten, flatten]

/-- Flattening after unflattening recovers the original flat point. -/
theorem flatten_unflatten
    (v : FlatVar m n → ℝ) :
    flatten (m := m) (n := n)
      (unflatten (m := m) (n := n) v) = v := by
  -- The flatten/unflatten pair is inverse by case splitting on the sum-type coordinate.
  funext z
  cases z with
  | inl ij =>
      cases ij
      rfl
  | inr j =>
      rfl

/-- The flattened easy-block row `y_ij - x_j ≤ 0` evaluates to the
expected difference on the flat point. -/
lemma easyBlockMatrix_mulVec_link
    (v : FlatVar m n → ℝ)
    (i : Fin m)
    (j : Fin n) :
    Matrix.mulVec (easyBlockMatrix (m := m) (n := n)) v (Sum.inl (i, j)) =
      v (Sum.inl (i, j)) - v (Sum.inr j) := by
  -- `simp` collapses the row to the unique assignment coordinate and the matching opening
  -- coordinate.
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hsel :
      ∑ x : Fin m, ∑ x_1 : Fin n,
          (if i = x ∧ j = x_1 then v (Sum.inl (x, x_1)) else 0) =
        v (Sum.inl (i, j)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      have hix : i ≠ x := fun h ↦ hxi h.symm
      simp [hix]
    · intro hi
      simp at hi
  simpa [sub_eq_add_neg, easyBlockMatrix] using
    congrArg (fun t : ℝ ↦ t + -v (Sum.inr j)) hsel

/-- The flattened easy-block row `x_j ≤ 1` reads off the opening
coordinate `x_j`. -/
lemma easyBlockMatrix_mulVec_bound
    (v : FlatVar m n → ℝ)
    (j : Fin n) :
    Matrix.mulVec (easyBlockMatrix (m := m) (n := n)) v (Sum.inr j) =
      v (Sum.inr j) := by
  -- The upper-bound row has a single nonzero coefficient on the opening variable `x_j`.
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [easyBlockMatrix]

/-- The positive split assignment row evaluates to the assignment-row
sum `∑_j y_ij`. -/
lemma splitAssignmentMatrix_mulVec_pos
    (v : FlatVar m n → ℝ)
    (i : Fin m) :
    Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n)) v (Sum.inl i) =
      ∑ j, v (Sum.inl (i, j)) := by
  -- The positive split row picks out exactly the assignment coordinates in row `i`.
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [splitAssignmentMatrix]
  · intro x _ hxi
    have hix : i ≠ x := fun h ↦ hxi h.symm
    simp [splitAssignmentMatrix, hix]
  · intro hi
    simp at hi

/-- The negative split assignment row evaluates to
`-∑_j y_ij`. -/
lemma splitAssignmentMatrix_mulVec_neg
    (v : FlatVar m n → ℝ)
    (i : Fin m) :
    Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n)) v (Sum.inr i) =
      -∑ j, v (Sum.inl (i, j)) := by
  -- The negative split row is the negated copy of the same assignment-row sum.
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [splitAssignmentMatrix]
  · intro x _ hxi
    have hix : i ≠ x := fun h ↦ hxi h.symm
    simp [splitAssignmentMatrix, hix]
  · intro hi
    simp at hi

/-- The flattened objective vector evaluates to the original
facility-location objective on the unflattened point. -/
lemma flatObjective_dotProduct
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)) :
    dotProduct (flatObjective (m := m) (n := n) c f)
        (flatten (m := m) (n := n) xy) =
      objective c f xy := by
  rcases xy with ⟨y, x⟩
  -- Splitting the sum-type coordinates recovers the `y`-part and the `x`-part of the objective.
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    objective_mk]
  simp [flatObjective, flatten]
  ring

/-- The split assignment penalty with real multipliers `μ, ν`
collapses to the unrestricted penalty with multiplier `μ - ν`. -/
lemma splitPenalty_eq
    (mu nu : Fin m → ℝ)
    (xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)) :
    dotProduct (Sum.elim mu nu)
        (splitAssignmentRhs (m := m) -
          Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
            (flatten (m := m) (n := n) xy)) =
      ∑ i, (mu i - nu i) * (1 - ∑ j, xy.1 i j) := by
  rcases xy with ⟨y, x⟩
  -- Evaluate the positive and negative split rows separately, then regroup the row penalties.
  have hExpand :
      dotProduct (Sum.elim mu nu)
          (splitAssignmentRhs (m := m) -
            Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
              (flatten (m := m) (n := n) (y, x))) =
        ∑ i, (mu i * (1 - ∑ j, y i j) + nu i * (-1 + ∑ j, y i j)) := by
    simp [dotProduct, Fintype.sum_sum_type, splitAssignmentRhs,
      flatten, splitAssignmentMatrix_mulVec_pos,
      splitAssignmentMatrix_mulVec_neg, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc, left_distrib, ← Finset.sum_add_distrib]
  have hRegroup :
      ∑ i, (mu i * (1 - ∑ j, y i j) + nu i * (-1 + ∑ j, y i j)) =
        ∑ i, (mu i - nu i) * (1 - ∑ j, y i j) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    ring
  exact hExpand.trans hRegroup

/-- The split-row penalized objective on the flattened variables
matches the facility-location Lagrangian objective with unrestricted multiplier `μ - ν`. -/
lemma splitObjective_eq_lagrangianObjective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (mu nu : Fin m → ℝ)
    (xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)) :
    dotProduct (flatObjective (m := m) (n := n) c f)
        (flatten (m := m) (n := n) xy) +
      dotProduct (Sum.elim mu nu)
        (splitAssignmentRhs (m := m) -
          Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
            (flatten (m := m) (n := n) xy)) =
      facility_location_lagrangian_relaxation_value c f (fun i ↦ mu i - nu i) xy.2 xy.1 := by
  rcases xy with ⟨y, x⟩
  -- First rewrite the flattened objective and the split-row penalty in the original facility-
  -- location coordinates.
  rw [flatObjective_dotProduct, splitPenalty_eq,
    objective_mk, facility_location_lagrangian_relaxation_value]
  -- Then expand the split-row penalty into the row constants minus the rowwise assignment sums.
  have hpenalty :
      ∑ i, (mu i - nu i) * (1 - ∑ j, y i j) =
        (∑ i, (mu i - nu i)) - ∑ i, ∑ j, (mu i - nu i) * y i j := by
    have hmul :
        ∑ i, (mu i - nu i) * ∑ j, y i j =
          ∑ i, ∑ j, (mu i - nu i) * y i j := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mul_sum]
    calc
      ∑ i, (mu i - nu i) * (1 - ∑ j, y i j) =
          ∑ i, ((mu i - nu i) - (mu i - nu i) * ∑ j, y i j) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = (∑ i, (mu i - nu i)) - ∑ i, ((mu i - nu i) * ∑ j, y i j) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ i, (mu i - nu i)) - ∑ i, ∑ j, (mu i - nu i) * y i j := by
            rw [hmul]
  -- Finally, expand the Lagrangian coefficients and swap the double sums into the same normal
  -- form on both sides.
  rw [hpenalty]
  have hsumObjective :
      ∑ i, ∑ j, c i j * y i j =
        ∑ j, ∑ i, c i j * y i j := by
    rw [Finset.sum_comm]
  have hsumPenalty :
      ∑ i, ∑ j, (mu i - nu i) * y i j =
        ∑ j, ∑ i, (mu i - nu i) * y i j := by
    rw [Finset.sum_comm]
  have hfacilityPenaltyCombine :
      (∑ j, ∑ i, c i j * y i j) - (∑ j, ∑ i, (mu i - nu i) * y i j) =
        ∑ j, (∑ i, c i j * y i j - ∑ i, (mu i - nu i) * y i j) := by
    rw [← Finset.sum_sub_distrib]
  have hfacilitySplit :
      (∑ j, (∑ i, c i j * y i j - ∑ i, (mu i - nu i) * y i j)) - ∑ j, f j * x j =
        ∑ j, ((∑ i, c i j * y i j - ∑ i, (mu i - nu i) * y i j) - f j * x j) := by
    rw [← Finset.sum_sub_distrib]
  calc
    (∑ i, ∑ j, c i j * y i j) - ∑ j, f j * x j +
        ((∑ i, (mu i - nu i)) - ∑ i, ∑ j, (mu i - nu i) * y i j) =
      (∑ i, (mu i - nu i)) +
        ((∑ i, ∑ j, c i j * y i j) - ∑ i, ∑ j, (mu i - nu i) * y i j - ∑ j, f j * x j) := by
          ring
    _ = (∑ i, (mu i - nu i)) +
        ((∑ j, ∑ i, c i j * y i j) - (∑ j, ∑ i, (mu i - nu i) * y i j) - ∑ j, f j * x j) := by
          rw [hsumObjective, hsumPenalty]
    _ = (∑ i, (mu i - nu i)) +
        ∑ j, ((∑ i, c i j * y i j - ∑ i, (mu i - nu i) * y i j) - f j * x j) := by
          rw [hfacilityPenaltyCombine, hfacilitySplit]
    _ = (∑ i, (mu i - nu i)) +
        ∑ j, ((∑ i, (c i j - (mu i - nu i)) * y i j) - f j * x j) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hrow :
              ∑ i, c i j * y i j - ∑ i, (mu i - nu i) * y i j =
                ∑ i, (c i j - (mu i - nu i)) * y i j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
          rw [hrow]

/-- The flattened variable owner reindexed to
`Fin (m * n + n)`. -/
private abbrev facilityLocationFlatVarEquiv (m n : ℕ) :
    FlatVar m n ≃ Fin (m * n + n) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- The split-row owner reindexed to `Fin (m + m)`. -/
private abbrev facilityLocationSplitRowEquiv (m : ℕ) :
    SplitRow m ≃ Fin (m + m) :=
  finSumFinEquiv

/-- The easy-block matrix on explicit `Fin` owners. -/
private abbrev facilityLocationEasyBlockMatrixFin (m n : ℕ) :
    Matrix (Fin (m * n + n)) (Fin (m * n + n)) ℝ :=
  (easyBlockMatrix (m := m) (n := n)).reindex
    (facilityLocationFlatVarEquiv m n) (facilityLocationFlatVarEquiv m n)

/-- The easy-block right-hand side on explicit `Fin` owners. -/
private abbrev facilityLocationEasyBlockRhsFin (m n : ℕ) :
    Fin (m * n + n) → ℝ :=
  easyBlockRhs (m := m) (n := n) ∘ (facilityLocationFlatVarEquiv m n).symm

/-- The split assignment matrix on explicit `Fin` owners. -/
private abbrev facilityLocationSplitAssignmentMatrixFin (m n : ℕ) :
    Matrix (Fin (m + m)) (Fin (m * n + n)) ℝ :=
  (splitAssignmentMatrix (m := m) (n := n)).reindex
    (facilityLocationSplitRowEquiv m) (facilityLocationFlatVarEquiv m n)

/-- The split assignment right-hand side on explicit `Fin` owners. -/
private abbrev facilityLocationSplitAssignmentRhsFin (m : ℕ) :
    Fin (m + m) → ℝ :=
  splitAssignmentRhs (m := m) ∘ (facilityLocationSplitRowEquiv m).symm

/-- After reindexing the easy-block matrix to `Fin` owners, the
linking row still evaluates to `y_ij - x_j`. -/
private lemma facilityLocationEasyBlockMatrixFin_mulVec_link
    (v : Fin (m * n + n) → ℝ)
    (i : Fin m)
    (j : Fin n) :
    Matrix.mulVec (facilityLocationEasyBlockMatrixFin m n) v
        (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) =
      v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) -
        v (facilityLocationFlatVarEquiv m n (Sum.inr j)) := by
  let eVar : FlatVar m n ≃ Fin (m * n + n) := facilityLocationFlatVarEquiv m n
  -- Reindex back to the sum-type owner, then reuse the already-proved row evaluation there.
  have hmul :=
    Matrix.submatrix_mulVec_equiv (easyBlockMatrix (m := m) (n := n)) v
      eVar.symm eVar.symm
  calc
    Matrix.mulVec (facilityLocationEasyBlockMatrixFin m n) v
        (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) =
      Matrix.mulVec (easyBlockMatrix (m := m) (n := n)) (v ∘ eVar)
        (Sum.inl (i, j)) := by
        simpa [facilityLocationEasyBlockMatrixFin, eVar] using
          congrFun hmul (eVar (Sum.inl (i, j)))
    _ = (v ∘ eVar) (Sum.inl (i, j)) - (v ∘ eVar) (Sum.inr j) := by
        simpa [Function.comp_apply] using
          easyBlockMatrix_mulVec_link (m := m) (n := n) (v := v ∘ eVar) i j
    _ = v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) -
        v (facilityLocationFlatVarEquiv m n (Sum.inr j)) := rfl

/-- After reindexing the easy-block matrix to `Fin` owners, the
upper-bound row still reads off `x_j`. -/
private lemma facilityLocationEasyBlockMatrixFin_mulVec_bound
    (v : Fin (m * n + n) → ℝ)
    (j : Fin n) :
    Matrix.mulVec (facilityLocationEasyBlockMatrixFin m n) v
        (facilityLocationFlatVarEquiv m n (Sum.inr j)) =
      v (facilityLocationFlatVarEquiv m n (Sum.inr j)) := by
  let eVar : FlatVar m n ≃ Fin (m * n + n) := facilityLocationFlatVarEquiv m n
  -- Reindex back to the sum-type owner, then use the original easy-block upper-bound row.
  have hmul :=
    Matrix.submatrix_mulVec_equiv (easyBlockMatrix (m := m) (n := n)) v
      eVar.symm eVar.symm
  calc
    Matrix.mulVec (facilityLocationEasyBlockMatrixFin m n) v
        (facilityLocationFlatVarEquiv m n (Sum.inr j)) =
      Matrix.mulVec (easyBlockMatrix (m := m) (n := n)) (v ∘ eVar) (Sum.inr j) := by
        simpa [facilityLocationEasyBlockMatrixFin, eVar] using congrFun hmul (eVar (Sum.inr j))
    _ = (v ∘ eVar) (Sum.inr j) := by
        simpa [Function.comp_apply] using
          easyBlockMatrix_mulVec_bound (m := m) (n := n) (v := v ∘ eVar) j
    _ = v (facilityLocationFlatVarEquiv m n (Sum.inr j)) := rfl

/-- After reindexing the split assignment matrix to `Fin` owners, the
positive row still evaluates to `∑_j y_ij`. -/
private lemma facilityLocationSplitAssignmentMatrixFin_mulVec_pos
    (v : Fin (m * n + n) → ℝ)
    (i : Fin m) :
    Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v
        (facilityLocationSplitRowEquiv m (Sum.inl i)) =
      ∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) := by
  let eVar : FlatVar m n ≃ Fin (m * n + n) := facilityLocationFlatVarEquiv m n
  let eRow : SplitRow m ≃ Fin (m + m) := facilityLocationSplitRowEquiv m
  -- Reindex back to the sum-type row owner, then read off the positive assignment row there.
  have hmul :=
    Matrix.submatrix_mulVec_equiv (splitAssignmentMatrix (m := m) (n := n)) v
      eRow.symm eVar.symm
  calc
    Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v
        (facilityLocationSplitRowEquiv m (Sum.inl i)) =
      Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
        (v ∘ eVar) (Sum.inl i) := by
        simpa [facilityLocationSplitAssignmentMatrixFin, eVar, eRow] using
          congrFun hmul (eRow (Sum.inl i))
    _ = ∑ j, (v ∘ eVar) (Sum.inl (i, j)) := by
        simpa [Function.comp_apply] using
          splitAssignmentMatrix_mulVec_pos (m := m) (n := n) (v := v ∘ eVar) i
    _ = ∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rfl

/-- After reindexing the split assignment matrix to `Fin` owners, the
negative row still evaluates to `-∑_j y_ij`. -/
private lemma facilityLocationSplitAssignmentMatrixFin_mulVec_neg
    (v : Fin (m * n + n) → ℝ)
    (i : Fin m) :
    Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v
        (facilityLocationSplitRowEquiv m (Sum.inr i)) =
      -∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) := by
  let eVar : FlatVar m n ≃ Fin (m * n + n) := facilityLocationFlatVarEquiv m n
  let eRow : SplitRow m ≃ Fin (m + m) := facilityLocationSplitRowEquiv m
  -- Reindex back to the sum-type row owner, then read off the negative assignment row there.
  have hmul :=
    Matrix.submatrix_mulVec_equiv (splitAssignmentMatrix (m := m) (n := n)) v
      eRow.symm eVar.symm
  calc
    Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v
        (facilityLocationSplitRowEquiv m (Sum.inr i)) =
      Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
        (v ∘ eVar) (Sum.inr i) := by
        have hrow' := congrFun hmul (eRow (Sum.inr i))
        calc
          Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v
              (facilityLocationSplitRowEquiv m (Sum.inr i)) =
            Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
              (v ∘ eVar) (eRow.symm (eRow (Sum.inr i))) := by
                simpa [facilityLocationSplitAssignmentMatrixFin, eVar, eRow] using hrow'
          _ = Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
              (v ∘ eVar) (Sum.inr i) := by
                rw [eRow.symm_apply_apply]
    _ = -∑ j, (v ∘ eVar) (Sum.inl (i, j)) := by
        simpa [Function.comp_apply] using
          splitAssignmentMatrix_mulVec_neg (m := m) (n := n) (v := v ∘ eVar) i
    _ = -∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) := by
        simp [eVar, Function.comp_apply]

/-- After the explicit `Fin` reindex, the easy-block feasible set is
exactly the continuous facility-location relaxation feasible set. -/
private lemma facilityLocationFinReindexLagrangianFeasible_iff
    (v : Fin (m * n + n) → ℝ) :
    v ∈ nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
        (facilityLocationEasyBlockRhsFin m n) ↔
      unflatten (m := m) (n := n)
          (v ∘ facilityLocationFlatVarEquiv m n) ∈
        lagrangianFeasibleSet := by
  rw [mem_nonnegativePolyhedronLe_iff,
    mem_lagrangianFeasibleSet_iff]
  constructor
  · rintro ⟨hrows, hnonneg⟩
    -- Read the `Fin`-indexed inequalities back in the original facility-location coordinates.
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      simpa [unflatten, Function.comp_apply] using
        hnonneg (facilityLocationFlatVarEquiv m n (Sum.inl (i, j)))
    · intro i j
      have hdiff :
          v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) -
              v (facilityLocationFlatVarEquiv m n (Sum.inr j)) ≤ 0 := by
        have hrow :=
          hrows (facilityLocationFlatVarEquiv m n (Sum.inl (i, j)))
        rw [facilityLocationEasyBlockMatrixFin_mulVec_link] at hrow
        have hrow0 :
            v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) -
                v (facilityLocationFlatVarEquiv m n (Sum.inr j)) ≤ 0 := by
          simpa [easyBlockRhs, facilityLocationFlatVarEquiv] using hrow
        exact hrow0
      exact sub_nonpos.mp <| by
        simpa [unflatten, Function.comp_apply] using hdiff
    · intro j
      simpa [unflatten, Function.comp_apply] using
        hnonneg (facilityLocationFlatVarEquiv m n (Sum.inr j))
    · intro j
      have hrow := hrows (facilityLocationFlatVarEquiv m n (Sum.inr j))
      rw [facilityLocationEasyBlockMatrixFin_mulVec_bound] at hrow
      have hbound : v (facilityLocationFlatVarEquiv m n (Sum.inr j)) ≤ 1 := by
        simpa [facilityLocationEasyBlockRhsFin, facilityLocationFlatVarEquiv] using! hrow
      simpa [unflatten, Function.comp_apply] using hbound
  · intro hv
    rcases hv with ⟨hy_nonneg, hlink, hx_nonneg, hx_le_one⟩
    -- Case-split on each reindexed row and coordinate to rebuild the `Fin`-indexed inequalities.
    refine ⟨?_, ?_⟩
    · intro r
      rcases hsplit : (facilityLocationFlatVarEquiv m n).symm r with ij | j
      · rcases ij with ⟨i, j⟩
        have hr : r = facilityLocationFlatVarEquiv m n (Sum.inl (i, j)) := by
          exact ((facilityLocationFlatVarEquiv m n).apply_symm_apply r).symm.trans (congrArg (facilityLocationFlatVarEquiv m n) hsplit)
        rw [hr]
        have hdiff :
            v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) -
                v (facilityLocationFlatVarEquiv m n (Sum.inr j)) ≤ 0 := by
          exact sub_nonpos.mpr <| by
            simpa [unflatten, Function.comp_apply] using hlink i j
        have hrow :
            Matrix.mulVec (facilityLocationEasyBlockMatrixFin m n) v
                (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) ≤
              facilityLocationEasyBlockRhsFin m n
                (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) := by
          rw [facilityLocationEasyBlockMatrixFin_mulVec_link]
          simpa [easyBlockRhs, facilityLocationFlatVarEquiv] using hdiff
        exact hrow
      · have hr : r = facilityLocationFlatVarEquiv m n (Sum.inr j) := by
          exact ((facilityLocationFlatVarEquiv m n).apply_symm_apply r).symm.trans (congrArg (facilityLocationFlatVarEquiv m n) hsplit)
        rw [hr]
        have hrow :
            Matrix.mulVec (facilityLocationEasyBlockMatrixFin m n) v
                (facilityLocationFlatVarEquiv m n (Sum.inr j)) ≤
              facilityLocationEasyBlockRhsFin m n
                (facilityLocationFlatVarEquiv m n (Sum.inr j)) := by
          rw [facilityLocationEasyBlockMatrixFin_mulVec_bound]
          simpa [facilityLocationEasyBlockRhsFin, facilityLocationFlatVarEquiv,
            unflatten, Function.comp_apply] using! hx_le_one j
        exact hrow
    · intro r
      rcases hsplit : (facilityLocationFlatVarEquiv m n).symm r with ij | j
      · rcases ij with ⟨i, j⟩
        have hr : r = facilityLocationFlatVarEquiv m n (Sum.inl (i, j)) := by
          exact ((facilityLocationFlatVarEquiv m n).apply_symm_apply r).symm.trans (congrArg (facilityLocationFlatVarEquiv m n) hsplit)
        rw [hr]
        simpa [unflatten, Function.comp_apply] using hy_nonneg i j
      · have hr : r = facilityLocationFlatVarEquiv m n (Sum.inr j) := by
          exact ((facilityLocationFlatVarEquiv m n).apply_symm_apply r).symm.trans (congrArg (facilityLocationFlatVarEquiv m n) hsplit)
        rw [hr]
        simpa [unflatten, Function.comp_apply] using hx_nonneg j

/-- Feasibility for the numbered split assignment rows and the nonnegative linking polyhedron is
equivalent to feasibility of the corresponding assignment-opening pair in the LP relaxation. -/
private lemma facilityLocationFinReindexLpFeasible_iff
    (v : Fin (m * n + n) → ℝ) :
    v ∈ lagrangian_integer_feasible_set
        (facilityLocationSplitAssignmentMatrixFin m n)
        (facilityLocationSplitAssignmentRhsFin m)
        (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n)) ↔
      unflatten (m := m) (n := n)
          (v ∘ facilityLocationFlatVarEquiv m n) ∈
        lpFeasibleSet := by
  rw [mem_lagrangian_integer_feasible_set_iff]
  rw [mem_lpFeasibleSet_iff]
  constructor
  · rintro ⟨hEasy, hSplit⟩
    have hLag :=
      (facilityLocationFinReindexLagrangianFeasible_iff (m := m) (n := n) (v := v)).1 hEasy
    rcases hLag with ⟨hy_nonneg, hlink, hx_nonneg, hx_le_one⟩
    -- The easy block gives the continuous side constraints, and the split rows recover the row
    -- equalities.
    refine ⟨?_, hy_nonneg, hlink, hx_nonneg, hx_le_one⟩
    intro i
    have hpos :
        ∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) ≤ 1 := by
      have hrow := hSplit (facilityLocationSplitRowEquiv m (Sum.inl i))
      rw [facilityLocationSplitAssignmentMatrixFin_mulVec_pos] at hrow
      simpa [facilityLocationSplitAssignmentRhsFin, facilityLocationSplitRowEquiv] using! hrow
    have hneg :
        -∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) ≤ -1 := by
      have hrow := hSplit (facilityLocationSplitRowEquiv m (Sum.inr i))
      rw [facilityLocationSplitAssignmentMatrixFin_mulVec_neg] at hrow
      have hsymm :
          (facilityLocationSplitRowEquiv m).symm
              (facilityLocationSplitRowEquiv m (Sum.inr i)) = Sum.inr i := by
        simpa [facilityLocationSplitRowEquiv] using
          (finSumFinEquiv_symm_apply_natAdd (m := m) i)
      have hrhs :
          facilityLocationSplitAssignmentRhsFin m
              (facilityLocationSplitRowEquiv m (Sum.inr i)) = -1 := by
        change splitAssignmentRhs (m := m)
            ((facilityLocationSplitRowEquiv m).symm
              ((facilityLocationSplitRowEquiv m) (Sum.inr i))) = -1
        rw [hsymm, splitAssignmentRhs]
        rfl
      have hneg0 :
          -∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) ≤ -1 := by
        rwa [hrhs] at hrow
      exact hneg0
    have hEq :
        ∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) = 1 := by
      linarith
    simpa [unflatten, Function.comp_apply] using hEq
  · intro hv
    have hEasy :
        v ∈ nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n) := by
      refine (facilityLocationFinReindexLagrangianFeasible_iff (m := m) (n := n) (v := v)).2 ?_
      exact
        mem_lagrangianFeasibleSet_of_mem_lp hv
    rcases (mem_lpFeasibleSet_iff.mp hv) with
      ⟨hassign, -, _, _, _⟩
    -- Reindex each split row back to its facility row and insert the assignment equality.
    refine ⟨hEasy, ?_⟩
    intro r
    rcases hsplit : (facilityLocationSplitRowEquiv m).symm r with i | i
    · have hr : r = facilityLocationSplitRowEquiv m (Sum.inl i) := by
        simpa [hsplit] using ((facilityLocationSplitRowEquiv m).apply_symm_apply r).symm
      rw [hr]
      have hEq :
          ∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) = 1 := by
        simpa [unflatten, Function.comp_apply] using hassign i
      have hrow :
          Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v
              (facilityLocationSplitRowEquiv m (Sum.inl i)) ≤
            facilityLocationSplitAssignmentRhsFin m
              (facilityLocationSplitRowEquiv m (Sum.inl i)) := by
        rw [facilityLocationSplitAssignmentMatrixFin_mulVec_pos]
        simpa [facilityLocationSplitAssignmentRhsFin, facilityLocationSplitRowEquiv] using! hEq.le
      exact hrow
    · have hr : r = facilityLocationSplitRowEquiv m (Sum.inr i) := by
        simpa [hsplit] using ((facilityLocationSplitRowEquiv m).apply_symm_apply r).symm
      rw [hr]
      have hEq :
          -∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) = -1 := by
        have hassign' :
            ∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) = 1 := by
          simpa [unflatten, Function.comp_apply] using hassign i
        rw [hassign']
      have hrow :
          Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v
              (facilityLocationSplitRowEquiv m (Sum.inr i)) ≤
            facilityLocationSplitAssignmentRhsFin m
              (facilityLocationSplitRowEquiv m (Sum.inr i)) := by
        rw [facilityLocationSplitAssignmentMatrixFin_mulVec_neg]
        have hsymm :
            (facilityLocationSplitRowEquiv m).symm
                (facilityLocationSplitRowEquiv m (Sum.inr i)) = Sum.inr i := by
          simpa [facilityLocationSplitRowEquiv] using
            (finSumFinEquiv_symm_apply_natAdd (m := m) i)
        have hrhs :
            facilityLocationSplitAssignmentRhsFin m
                (facilityLocationSplitRowEquiv m (Sum.inr i)) = -1 := by
          change splitAssignmentRhs (m := m)
              ((facilityLocationSplitRowEquiv m).symm
                ((facilityLocationSplitRowEquiv m) (Sum.inr i))) = -1
          rw [hsymm, splitAssignmentRhs]
          rfl
        have hneg0 :
            -∑ j, v (facilityLocationFlatVarEquiv m n (Sum.inl (i, j))) ≤ -1 := by
          linarith
        rwa [hrhs]
      exact hrow

/-- The reindexed easy-block feasible set is convex because it is the
intersection of a polyhedron with the nonnegative orthant. -/
private lemma facilityLocationEasyBlockFin_convex :
    Convex ℝ (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
      (facilityLocationEasyBlockRhsFin m n)) := by
  -- Convexity is inherited from the row-inequality polyhedron and the coordinatewise lower bound.
  exact
    (convex_primal_feasible_region (facilityLocationEasyBlockMatrixFin m n)
      (facilityLocationEasyBlockRhsFin m n)).inter (convex_Ici 0)

/-- The reindexed flat objective computes the same dot product as the
sum-type objective before reindexing. -/
private lemma facilityLocationFlatObjectiveFin_dotProduct
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (v : Fin (m * n + n) → ℝ) :
    dotProduct
        ((flatObjective (m := m) (n := n) c f) ∘
          (facilityLocationFlatVarEquiv m n).symm)
        v =
      dotProduct (flatObjective (m := m) (n := n) c f)
        (v ∘ facilityLocationFlatVarEquiv m n) := by
  -- Reindex the finite owner back to the sum-type coordinates in the dot product.
  exact
    comp_equiv_symm_dotProduct
      (u := flatObjective (m := m) (n := n) c f)
      (x := v)
      (e := facilityLocationFlatVarEquiv m n)

/-- The reindexed flat objective matches the original facility-location
objective on the unflattened point. -/
private lemma facilityLocationFlatObjectiveFin_dotProduct_eq_objective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (v : Fin (m * n + n) → ℝ) :
    dotProduct
        ((flatObjective (m := m) (n := n) c f) ∘
          (facilityLocationFlatVarEquiv m n).symm)
        v =
      objective c f
        (unflatten (m := m) (n := n)
          (v ∘ facilityLocationFlatVarEquiv m n)) := by
  -- First move the dot product back to the sum-type owner, then use the existing flatten bridge.
  rw [facilityLocationFlatObjectiveFin_dotProduct]
  simpa [Function.comp_apply, flatten_unflatten] using
    flatObjective_dotProduct (m := m) (n := n) c f
      (unflatten (m := m) (n := n)
        (v ∘ facilityLocationFlatVarEquiv m n))

/-- Extract the positive split-row multipliers from a reindexed
multiplier vector. -/
private def facilityLocationSplitMultiplierPos
    (lam : Fin (m + m) → ℝ) :
    Fin m → ℝ :=
  fun i ↦ lam (facilityLocationSplitRowEquiv m (Sum.inl i))

/-- Extract the negative split-row multipliers from a reindexed
multiplier vector. -/
private def facilityLocationSplitMultiplierNeg
    (lam : Fin (m + m) → ℝ) :
    Fin m → ℝ :=
  fun i ↦ lam (facilityLocationSplitRowEquiv m (Sum.inr i))

/-- The extracted positive/negative split multipliers reconstruct the
original `Fin (m + m)` multiplier vector. -/
private lemma facilityLocationSplitMultiplier_reconstruct
    (lam : Fin (m + m) → ℝ) :
    Sum.elim
        (facilityLocationSplitMultiplierPos (m := m) lam)
        (facilityLocationSplitMultiplierNeg (m := m) lam) ∘
      (facilityLocationSplitRowEquiv m).symm = lam :=
by
  -- Reindex the `Fin (m + m)` owner back to the split-row sum type and read off each branch.
  funext r
  rcases hsplit : (facilityLocationSplitRowEquiv m).symm r with i | i
  · have hr : r = facilityLocationSplitRowEquiv m (Sum.inl i) := by
      simpa [hsplit] using ((facilityLocationSplitRowEquiv m).apply_symm_apply r).symm
    calc
      ((Sum.elim
          (facilityLocationSplitMultiplierPos (m := m) lam)
          (facilityLocationSplitMultiplierNeg (m := m) lam)) ∘
          (facilityLocationSplitRowEquiv m).symm) r =
          (Sum.elim
            (facilityLocationSplitMultiplierPos (m := m) lam)
            (facilityLocationSplitMultiplierNeg (m := m) lam)) (Sum.inl i) := by
              simp [Function.comp_apply, hsplit]
      _ = lam (facilityLocationSplitRowEquiv m (Sum.inl i)) := rfl
      _ = lam r := by rw [hr]
  · have hr : r = facilityLocationSplitRowEquiv m (Sum.inr i) := by
      simpa [hsplit] using ((facilityLocationSplitRowEquiv m).apply_symm_apply r).symm
    calc
      ((Sum.elim
          (facilityLocationSplitMultiplierPos (m := m) lam)
          (facilityLocationSplitMultiplierNeg (m := m) lam)) ∘
          (facilityLocationSplitRowEquiv m).symm) r =
          (Sum.elim
            (facilityLocationSplitMultiplierPos (m := m) lam)
            (facilityLocationSplitMultiplierNeg (m := m) lam)) (Sum.inr i) := by
              simp [Function.comp_apply, hsplit]
      _ = lam (facilityLocationSplitRowEquiv m (Sum.inr i)) := rfl
      _ = lam r := by rw [hr]

/-- The reindexed split-row slack vector is exactly the original
split-row slack vector transported through the row equivalence. -/
private lemma facilityLocationSplitAssignmentSlackFin_eq
    (v : Fin (m * n + n) → ℝ) :
    facilityLocationSplitAssignmentRhsFin m -
        Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v =
      (fun r ↦
        splitAssignmentRhs (m := m) ((facilityLocationSplitRowEquiv m).symm r) -
          Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
            (v ∘ facilityLocationFlatVarEquiv m n) ((facilityLocationSplitRowEquiv m).symm r)) := by
  let eVar : FlatVar m n ≃ Fin (m * n + n) := facilityLocationFlatVarEquiv m n
  let eRow : SplitRow m ≃ Fin (m + m) := facilityLocationSplitRowEquiv m
  have hmul :=
    Matrix.submatrix_mulVec_equiv (splitAssignmentMatrix (m := m) (n := n)) v
      eRow.symm eVar.symm
  -- The reindexed right-hand side and the reindexed matrix-vector product transport together.
  funext r
  have hmulr := congrFun hmul r
  exact congrArg (fun z : ℝ ↦ facilityLocationSplitAssignmentRhsFin m r - z) hmulr

/-- The reindexed split objective matches the
facility-location Lagrangian objective with multiplier `μ - ν`. -/
private lemma splitFinLagrangianObjective_eq_facilityLocationLagrangianObjective
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin (m + m) → ℝ)
    (v : Fin (m * n + n) → ℝ) :
    dotProduct
        ((flatObjective (m := m) (n := n) c f) ∘
          (facilityLocationFlatVarEquiv m n).symm)
        v +
      dotProduct lam
        (facilityLocationSplitAssignmentRhsFin m -
          Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v) =
      facility_location_lagrangian_relaxation_value c f
        (fun i ↦
          facilityLocationSplitMultiplierPos (m := m) lam i -
            facilityLocationSplitMultiplierNeg (m := m) lam i)
        (unflatten (m := m) (n := n)
          (v ∘ facilityLocationFlatVarEquiv m n)).2
        (unflatten (m := m) (n := n)
          (v ∘ facilityLocationFlatVarEquiv m n)).1 :=
by
  let eVar : FlatVar m n ≃ Fin (m * n + n) := facilityLocationFlatVarEquiv m n
  let eRow : SplitRow m ≃ Fin (m + m) := facilityLocationSplitRowEquiv m
  let slack : SplitRow m → ℝ :=
    splitAssignmentRhs (m := m) -
      Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n)) (v ∘ eVar)
  let xy :
      (Fin m → Fin n → ℝ) × (Fin n → ℝ) :=
    unflatten (m := m) (n := n) (v ∘ eVar)
  have hlam :
      lam ∘ eRow =
        Sum.elim
          (facilityLocationSplitMultiplierPos (m := m) lam)
          (facilityLocationSplitMultiplierNeg (m := m) lam) := by
    -- On each split-row branch, the positive and negative extracted multipliers recover `lam`.
    funext r
    cases r with
    | inl i =>
        rfl
    | inr i =>
        rfl
  have hslack :
      facilityLocationSplitAssignmentRhsFin m -
          Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v =
        slack ∘ eRow.symm := by
    -- The `Fin`-indexed split slack is just the original slack transported through the row
    -- equivalence.
    simpa [slack, eRow, eVar] using!
      facilityLocationSplitAssignmentSlackFin_eq (m := m) (n := n) (v := v)
  -- Move both the objective vector and the split slack back to the original sum-type owners.
  calc
    dotProduct
        ((flatObjective (m := m) (n := n) c f) ∘
          (facilityLocationFlatVarEquiv m n).symm)
        v +
      dotProduct lam
        (facilityLocationSplitAssignmentRhsFin m -
          Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v) =
        dotProduct (flatObjective (m := m) (n := n) c f) (v ∘ eVar) +
          dotProduct
            (Sum.elim
              (facilityLocationSplitMultiplierPos (m := m) lam)
              (facilityLocationSplitMultiplierNeg (m := m) lam))
            slack := by
          rw [facilityLocationFlatObjectiveFin_dotProduct]
          rw [hslack]
          rw [dotProduct_comp_equiv_symm (u := lam) (x := slack) (e := eRow)]
          simp [hlam, eVar, eRow]
    _ =
        dotProduct (flatObjective (m := m) (n := n) c f)
            (flatten (m := m) (n := n) xy) +
          dotProduct
            (Sum.elim
              (facilityLocationSplitMultiplierPos (m := m) lam)
              (facilityLocationSplitMultiplierNeg (m := m) lam))
            (splitAssignmentRhs (m := m) -
              Matrix.mulVec (splitAssignmentMatrix (m := m) (n := n))
                (flatten (m := m) (n := n) xy)) := by
          -- The unflatten/flatten equivalence lets us reuse the already-proved sum-type bridge.
          simp [xy, slack, flatten_unflatten, eVar]
    _ =
        facility_location_lagrangian_relaxation_value c f
          (fun i ↦
            facilityLocationSplitMultiplierPos (m := m) lam i -
              facilityLocationSplitMultiplierNeg (m := m) lam i)
          xy.2 xy.1 := by
          simpa using
            splitObjective_eq_lagrangianObjective
              (m := m) (n := n) c f
              (facilityLocationSplitMultiplierPos (m := m) lam)
              (facilityLocationSplitMultiplierNeg (m := m) lam)
              xy
    _ = facility_location_lagrangian_relaxation_value c f
          (fun i ↦
            facilityLocationSplitMultiplierPos (m := m) lam i -
              facilityLocationSplitMultiplierNeg (m := m) lam i)
          (unflatten (m := m) (n := n)
            (v ∘ facilityLocationFlatVarEquiv m n)).2
          (unflatten (m := m) (n := n)
            (v ∘ facilityLocationFlatVarEquiv m n)).1 := by
          rfl

/-- The binary relaxation optimizer satisfies the nonnegativity, linking, and opening bound
constraints of the continuous Lagrangian relaxation. -/
private lemma lagrangianSolution_memUncapacitatedRelaxationFeasibleSet
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ) :
    lagrangian_relaxation_solution c f lam ∈
      lagrangianFeasibleSet := by
  rw [mem_lagrangianFeasibleSet_iff]
  rcases
      (mem_facility_location_lagrangian_relaxation_feasible_set_iff.mp
        (lagrangian_relaxation_solution_mem_feasible_set c f lam)) with
    ⟨hlink, hybin, hxbin⟩
  refine ⟨?_, hlink, ?_, ?_⟩
  · -- Binary assignment coordinates are automatically nonnegative.
    intro i j
    rcases hybin i j with hij | hij <;> simp [hij]
  · -- Binary opening coordinates are automatically nonnegative.
    intro j
    rcases hxbin j with hj | hj <;> simp [hj]
  · -- Binary opening coordinates are bounded above by `1`.
    intro j
    rcases hxbin j with hj | hj <;> simp [hj]

/-- Every continuous-relaxation column contribution is bounded by the
positive part of the corresponding reduced profit. -/
private lemma relaxedColumnContribution_le_positivePartReducedProfit
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)}
    (hxy : xy ∈ lagrangianFeasibleSet)
    (j : Fin n) :
    ((∑ i, (c i j - lam i) * xy.1 i j) - f j * xy.2 j) ≤
      max (facility_location_reduced_profit c f lam j) 0 := by
  rcases (mem_lagrangianFeasibleSet_iff.mp hxy) with
    ⟨hy_nonneg, hlink, hx_nonneg, hx_le_one⟩
  have hterm :
      ∀ i, (c i j - lam i) * xy.1 i j ≤ max (c i j - lam i) 0 * xy.2 j := by
    intro i
    by_cases hij : 0 ≤ c i j - lam i
    · -- Positive coefficients are controlled by the linking inequality `y_ij ≤ x_j`.
      have hmax : max (c i j - lam i) 0 = c i j - lam i := max_eq_left hij
      calc
        (c i j - lam i) * xy.1 i j ≤ (c i j - lam i) * xy.2 j := by
          exact mul_le_mul_of_nonneg_left (hlink i j) hij
        _ = max (c i j - lam i) 0 * xy.2 j := by rw [hmax]
    · -- Nonpositive coefficients contribute at most `0`, hence at most the positive-part term.
      have hcoeff : c i j - lam i ≤ 0 := le_of_not_ge hij
      have hmax : max (c i j - lam i) 0 = 0 := max_eq_right hcoeff
      calc
        (c i j - lam i) * xy.1 i j ≤ 0 := by
          exact mul_nonpos_of_nonpos_of_nonneg hcoeff (hy_nonneg i j)
        _ = max (c i j - lam i) 0 * xy.2 j := by simp [hmax]
  have hsum :
      ∑ i, (c i j - lam i) * xy.1 i j ≤
        ∑ i, max (c i j - lam i) 0 * xy.2 j := by
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hreduced :
      ((∑ i, max (c i j - lam i) 0) - f j) * xy.2 j ≤
        max (facility_location_reduced_profit c f lam j) 0 := by
    by_cases hr : 0 ≤ facility_location_reduced_profit c f lam j
    · -- If the reduced profit is nonnegative, the opening variable scales it by at most `1`.
      have hmax :
          max (facility_location_reduced_profit c f lam j) 0 =
            facility_location_reduced_profit c f lam j := max_eq_left hr
      have hmul :
          facility_location_reduced_profit c f lam j * xy.2 j ≤
            facility_location_reduced_profit c f lam j := by
        calc
          facility_location_reduced_profit c f lam j * xy.2 j ≤
              facility_location_reduced_profit c f lam j * 1 := by
                exact mul_le_mul_of_nonneg_left (hx_le_one j) hr
          _ = facility_location_reduced_profit c f lam j := by ring_nf
      calc
        ((∑ i, max (c i j - lam i) 0) - f j) * xy.2 j =
            facility_location_reduced_profit c f lam j * xy.2 j := by
              rw [facility_location_reduced_profit]
        _ ≤ facility_location_reduced_profit c f lam j := hmul
        _ = max (facility_location_reduced_profit c f lam j) 0 := by rw [hmax]
    · -- If the reduced profit is nonpositive, the column contribution is at most `0`.
      have hrle : facility_location_reduced_profit c f lam j ≤ 0 := le_of_not_ge hr
      have hmax :
          max (facility_location_reduced_profit c f lam j) 0 = 0 := max_eq_right hrle
      calc
        ((∑ i, max (c i j - lam i) 0) - f j) * xy.2 j =
            facility_location_reduced_profit c f lam j * xy.2 j := by
              rw [facility_location_reduced_profit]
        _ ≤ 0 := by
          exact mul_nonpos_of_nonpos_of_nonneg hrle (hx_nonneg j)
        _ = max (facility_location_reduced_profit c f lam j) 0 := by rw [hmax]
  -- First replace every column term by its positive-part upper bound, then factor out `x_j`.
  calc
    ((∑ i, (c i j - lam i) * xy.1 i j) - f j * xy.2 j) ≤
        (∑ i, max (c i j - lam i) 0 * xy.2 j) - f j * xy.2 j := by
          exact sub_le_sub_right hsum _
    _ = ((∑ i, max (c i j - lam i) 0) * xy.2 j) - f j * xy.2 j := by
          rw [← Finset.sum_mul]
    _ = ((∑ i, max (c i j - lam i) 0) - f j) * xy.2 j := by
          rw [← sub_mul]
    _ ≤ max (facility_location_reduced_profit c f lam j) 0 := hreduced

/-- On LP-feasible points the assignment-equality penalty vanishes, so
the Lagrangian objective agrees with the original LP objective. -/
lemma lagrangianObjective_eq_objective_of_mem_lp
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)}
    (hxy : xy ∈ lpFeasibleSet) :
    facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1 =
      objective c f xy := by
  rcases xy with ⟨y, x⟩
  rcases (mem_lpFeasibleSet_iff.mp hxy) with
    ⟨hassign, -, -, -, -⟩
  have hrow :
      ∀ i, lam i + ∑ j, (c i j - lam i) * y i j = ∑ j, c i j * y i j := by
    intro i
    -- Use the row equation `∑_j y_ij = 1` to cancel the Lagrange multiplier in row `i`.
    calc
      lam i + ∑ j, (c i j - lam i) * y i j =
          lam i + ((∑ j, c i j * y i j) - ∑ j, lam i * y i j) := by
            simp_rw [sub_mul]
            rw [Finset.sum_sub_distrib]
      _ = lam i + ((∑ j, c i j * y i j) - lam i * ∑ j, y i j) := by
            rw [← Finset.mul_sum]
      _ = lam i + ((∑ j, c i j * y i j) - lam i * 1) := by rw [hassign i]
      _ = ∑ j, c i j * y i j := by
            ring_nf
  -- Reindex the double sums rowwise and cancel the vanished penalty.
  calc
    facility_location_lagrangian_relaxation_value c f lam x y =
        ((∑ i, lam i) + ∑ i, ∑ j, (c i j - lam i) * y i j) - ∑ j, f j * x j := by
          rw [facility_location_lagrangian_relaxation_value, Finset.sum_sub_distrib,
            Finset.sum_comm]
          ring_nf
    _ = (∑ i, ∑ j, c i j * y i j) - ∑ j, f j * x j := by
          congr 1
          calc
            (∑ i, lam i) + ∑ i, ∑ j, (c i j - lam i) * y i j =
                ∑ i, (lam i + ∑ j, (c i j - lam i) * y i j) := by
                  rw [← Finset.sum_add_distrib]
            _ = ∑ i, ∑ j, c i j * y i j := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  exact hrow i
    _ = objective c f (y, x) := by
          rw [objective_mk]

/-- Every feasible point of the continuous relaxation is bounded above
by the closed-form expression from part (i). -/
private lemma relaxationPointValue_le_closedForm
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ)
    {xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ)}
    (hxy : xy ∈ lagrangianFeasibleSet) :
    facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1 ≤
      (∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i := by
  have hcolumn :
      ∑ j, ((∑ i, (c i j - lam i) * xy.1 i j) - f j * xy.2 j) ≤
        ∑ j, max (facility_location_reduced_profit c f lam j) 0 := by
    -- Sum the columnwise positive-part bounds across all facilities.
    exact Finset.sum_le_sum fun j _ ↦
      relaxedColumnContribution_le_positivePartReducedProfit c f lam hxy j
  -- Add the constant `∑_i λ_i` to the summed column bound.
  calc
    facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1 =
        (∑ i, lam i) + ∑ j, ((∑ i, (c i j - lam i) * xy.1 i j) - f j * xy.2 j) := by
          rfl
    _ ≤ (∑ i, lam i) + ∑ j, max (facility_location_reduced_profit c f lam j) 0 := by
          simpa [add_assoc, add_comm, add_left_comm] using
            add_le_add_left hcolumn (∑ i, lam i)
    _ = (∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i := by
          rw [add_comm]

/-- Every LP-feasible point is bounded above by every Lagrangian
relaxation value, so the LP value is at most the dual value. -/
private lemma lpValueWithBot_le_lagrangianDualValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    lpValueWithBot c f ≤
      lagrangianDualValue c f := by
  classical
  rw [lagrangianDualValue_eq_sInf]
  refine le_csInf ?_ ?_
  · refine ⟨((lagrangianValue c f 0 : ℝ) :
      WithBot ℝ), ?_⟩
    exact ⟨0, rfl⟩
  rintro _ ⟨lam, rfl⟩
  rw [lpValueWithBot_eq_sSup]
  let S : Set (WithBot ℝ) :=
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        ((objective c f xy : ℝ) : WithBot ℝ)) ''
      lpFeasibleSet)
  change sSup S ≤ ((lagrangianValue c f lam : ℝ) :
    WithBot ℝ)
  by_cases hS : S.Nonempty
  · refine csSup_le hS ?_
    rintro _ ⟨xy, hxy, rfl⟩
    have hfeas :
        xy ∈ lagrangianFeasibleSet :=
      mem_lagrangianFeasibleSet_of_mem_lp hxy
    have hBdd :
        BddAbove
          ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
              facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1) ''
            lagrangianFeasibleSet) := by
      refine ⟨(∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i, ?_⟩
      rintro _ ⟨xy', hxy', rfl⟩
      exact relaxationPointValue_le_closedForm c f lam hxy'
    have hcandidateReal :
        facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1 ≤
          lagrangianValue c f lam := by
      rw [lagrangianValue_eq_sSup]
      exact le_csSup hBdd ⟨xy, hfeas, rfl⟩
    -- Rewrite the candidate value back to the original LP objective before inserting it into the
    -- relaxation supremum.
    exact
      (show ((objective c f xy : ℝ) : WithBot ℝ) ≤
          ((lagrangianValue c f lam : ℝ) : WithBot ℝ)
        by
          rw [← lagrangianObjective_eq_objective_of_mem_lp c f lam hxy]
          exact_mod_cast hcandidateReal)
  · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hEmpty]
    simp

/-- For every real assignment multiplier `λ`, the continuous Lagrangian relaxation value is
`∑_j ((∑_i (c_ij - λ_i)^+ - f_j)^+) + ∑_i λ_i`. -/
theorem lagrangianValue_eq
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ) :
    lagrangianValue c f lam =
      (∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i := by
  rw [lagrangianValue_eq_sSup]
  apply le_antisymm
  · have hNonempty :
        ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
            facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1) ''
          lagrangianFeasibleSet).Nonempty := by
      refine ⟨facility_location_lagrangian_relaxation_value c f lam
        (lagrangian_relaxation_solution c f lam).2
        (lagrangian_relaxation_solution c f lam).1, ?_⟩
      exact ⟨lagrangian_relaxation_solution c f lam,
        lagrangianSolution_memUncapacitatedRelaxationFeasibleSet c f lam, rfl⟩
    exact csSup_le hNonempty fun _ hx ↦ by
      rcases hx with ⟨xy, hxy, rfl⟩
      exact relaxationPointValue_le_closedForm c f lam hxy
  · -- Insert the binary relaxation optimizer as a witness for the supremum.
    have hBdd :
        BddAbove
          ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
              facility_location_lagrangian_relaxation_value c f lam xy.2 xy.1) ''
            lagrangianFeasibleSet) := by
      refine ⟨(∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i, ?_⟩
      rintro _ ⟨xy, hxy, rfl⟩
      exact relaxationPointValue_le_closedForm c f lam hxy
    refine le_csSup hBdd ?_
    refine ⟨lagrangian_relaxation_solution c f lam,
      lagrangianSolution_memUncapacitatedRelaxationFeasibleSet c f lam, ?_⟩
    -- The binary relaxation optimizer attains the positive-part bound in every column.
    change facility_location_lagrangian_relaxation_value c f lam
        (lagrangian_relaxation_solution c f lam).2
        (lagrangian_relaxation_solution c f lam).1 =
      (∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i
    rw [lagrangian_relaxation_solution_assignment, lagrangian_relaxation_solution_open]
    calc
      facility_location_lagrangian_relaxation_value c f lam
          (lagrangian_relaxation_open_decision c f lam)
          (lagrangian_relaxation_assignment_decision c f lam) =
            (∑ i, lam i) + ∑ j,
              ((∑ i, (c i j - lam i) *
                  lagrangian_relaxation_assignment_decision c f lam i j) -
                f j * lagrangian_relaxation_open_decision c f lam j) := by
                  rfl
      _ = (∑ i, lam i) + ∑ j, max (facility_location_reduced_profit c f lam j) 0 := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro j hj
            exact solution_column_objective_eq_positive_part_reduced_profit c f lam j
      _ = (∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i := by
            rw [add_comm]

/-- The binary relaxation optimizer attains the continuous facility-location Lagrangian value
for every real assignment multiplier. -/
lemma lagrangianSolution_attainsValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ) :
    facility_location_lagrangian_relaxation_value c f lam
        (lagrangian_relaxation_solution c f lam).2
        (lagrangian_relaxation_solution c f lam).1 =
      lagrangianValue c f lam :=
by
  -- Evaluate the explicit binary relaxation optimizer columnwise, then rewrite the resulting
  -- closed form using the relaxation value formula.
  calc
    facility_location_lagrangian_relaxation_value c f lam
        (lagrangian_relaxation_solution c f lam).2
        (lagrangian_relaxation_solution c f lam).1 =
          (∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i := by
            rw [lagrangian_relaxation_solution_assignment, lagrangian_relaxation_solution_open]
            calc
              facility_location_lagrangian_relaxation_value c f lam
                  (lagrangian_relaxation_open_decision c f lam)
                  (lagrangian_relaxation_assignment_decision c f lam) =
                    (∑ i, lam i) + ∑ j,
                      ((∑ i, (c i j - lam i) *
                          lagrangian_relaxation_assignment_decision c f lam i j) -
                        f j * lagrangian_relaxation_open_decision c f lam j) := by
                          rfl
              _ = (∑ i, lam i) + ∑ j, max (facility_location_reduced_profit c f lam j) 0 := by
                    congr 1
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    exact solution_column_objective_eq_positive_part_reduced_profit c f lam j
              _ = (∑ j, max (facility_location_reduced_profit c f lam j) 0) + ∑ i, lam i := by
                    rw [add_comm]
    _ = lagrangianValue c f lam := by
          rw [lagrangianValue_eq]

/-- Flattening and reindexing the binary relaxation optimizer produces
an integral point of the reindexed easy block. -/
private lemma lagrangianSolution_flattenFin_mem_pureIntegerPoints
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin m → ℝ) :
    (flatten (m := m) (n := n) (lagrangian_relaxation_solution c f lam) ∘
        (facilityLocationFlatVarEquiv m n).symm) ∈
      IntegerHull.points (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
        (facilityLocationEasyBlockRhsFin m n)) :=
by
  let v :
      Fin (m * n + n) → ℝ :=
    flatten (m := m) (n := n) (lagrangian_relaxation_solution c f lam) ∘
      (facilityLocationFlatVarEquiv m n).symm
  have hvcomp :
      v ∘ facilityLocationFlatVarEquiv m n =
        flatten (m := m) (n := n) (lagrangian_relaxation_solution c f lam) := by
    -- Reindexing forward and back on the flat owner is definitionally the identity.
    funext z
    simp [v]
  rw [IntegerHull.mem_points_iff_forall]
  refine ⟨?_, ?_⟩
  · -- The explicit binary relaxation optimizer is already feasible for the continuous relaxation.
    refine (facilityLocationFinReindexLagrangianFeasible_iff (m := m) (n := n) (v := v)).2 ?_
    rw [hvcomp, unflatten_flatten]
    exact lagrangianSolution_memUncapacitatedRelaxationFeasibleSet (m := m) (n := n) c f lam
  · -- Every reindexed coordinate is one of the binary values `0` or `1`, hence integral.
    intro r
    rcases hsplit : (facilityLocationFlatVarEquiv m n).symm r with ij | j
    · rcases ij with ⟨i, j⟩
      rcases
          (mem_facility_location_lagrangian_relaxation_feasible_set_iff.mp
            (lagrangian_relaxation_solution_mem_feasible_set c f lam)).2.1 i j with hij | hij
      · refine ⟨0, ?_⟩
        simpa only [v, Function.comp_apply, hsplit, flatten, Int.cast_zero, Int.cast_one] using hij
      · refine ⟨1, ?_⟩
        simpa only [v, Function.comp_apply, hsplit, flatten, Int.cast_zero, Int.cast_one] using hij
    · have hcoord :
        v r = (lagrangian_relaxation_solution c f lam).2 j := by
          simp only [v, Function.comp_apply, hsplit, flatten]
      rcases
          (mem_facility_location_lagrangian_relaxation_feasible_set_iff.mp
            (lagrangian_relaxation_solution_mem_feasible_set c f lam)).2.2 j with hj | hj
      · refine ⟨0, ?_⟩
        simpa only [v, Function.comp_apply, hsplit, flatten, Int.cast_zero, Int.cast_one] using hj
      · refine ⟨1, ?_⟩
        simpa only [v, Function.comp_apply, hsplit, flatten, Int.cast_zero, Int.cast_one] using hj

/-- Before any convex-hull rewrite, the reindexed split Lagrangian
objective image over the easy block is exactly the facility-location Lagrangian objective
image over `lagrangianFeasibleSet`. -/
private lemma facilityLocationFinLagrangianObjectiveImage_eq
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin (m + m) → ℝ) :
    Set.image
        (fun v : Fin (m * n + n) → ℝ ↦
          ((dotProduct
              ((flatObjective (m := m) (n := n) c f) ∘
                (facilityLocationFlatVarEquiv m n).symm)
              v +
            dotProduct lam
              (facilityLocationSplitAssignmentRhsFin m -
                Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v) : ℝ) : EReal))
        (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n)) =
      Set.image
        (fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
          ((facility_location_lagrangian_relaxation_value c f
              (fun i ↦
                facilityLocationSplitMultiplierPos (m := m) lam i -
                  facilityLocationSplitMultiplierNeg (m := m) lam i)
              xy.2 xy.1 : ℝ) : EReal))
        lagrangianFeasibleSet := by
  -- Both directions use the same `Fin`/sum-type reindexing bridge for feasible points and the
  -- pointwise split-objective normalization established above.
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨unflatten (m := m) (n := n)
        (v ∘ facilityLocationFlatVarEquiv m n), ?_, ?_⟩
    · exact (facilityLocationFinReindexLagrangianFeasible_iff (m := m) (n := n) (v := v)).1 hv
    · simpa using
        congrArg
          (fun t : ℝ ↦ (t : EReal))
          (splitFinLagrangianObjective_eq_facilityLocationLagrangianObjective
            (m := m) (n := n) c f lam v).symm
  · rintro ⟨xy, hxy, rfl⟩
    let v : Fin (m * n + n) → ℝ :=
      flatten (m := m) (n := n) xy ∘
        (facilityLocationFlatVarEquiv m n).symm
    have hvComp :
        v ∘ facilityLocationFlatVarEquiv m n =
          flatten (m := m) (n := n) xy := by
      -- Reindexing forward after reindexing backward is the identity on flat coordinates.
      funext z
      simp [v]
    have hvUnflatten :
        unflatten (m := m) (n := n)
            (v ∘ facilityLocationFlatVarEquiv m n) = xy := by
      -- Flattening then unflattening is the identity on the facility-location coordinates.
      rw [hvComp, unflatten_flatten]
    refine ⟨v, ?_, ?_⟩
    · -- Reflatten the facility-location point and transport feasibility back to `Fin` owners.
      refine (facilityLocationFinReindexLagrangianFeasible_iff (m := m) (n := n) (v := v)).2 ?_
      rw [hvUnflatten]
      exact hxy
    · -- The reindexed split objective is definitionally the same point after reflattening.
      calc
        ((dotProduct
            ((flatObjective (m := m) (n := n) c f) ∘
              (facilityLocationFlatVarEquiv m n).symm)
            v +
          dotProduct lam
            (facilityLocationSplitAssignmentRhsFin m -
              Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v) : ℝ) : EReal) =
            ((facility_location_lagrangian_relaxation_value c f
                (fun i ↦
                  facilityLocationSplitMultiplierPos (m := m) lam i -
                    facilityLocationSplitMultiplierNeg (m := m) lam i)
                (unflatten (m := m) (n := n)
                  (v ∘ facilityLocationFlatVarEquiv m n)).2
                (unflatten (m := m) (n := n)
                  (v ∘ facilityLocationFlatVarEquiv m n)).1 : ℝ) : EReal) := by
              exact
                congrArg
                  (fun t : ℝ ↦ (t : EReal))
                  (splitFinLagrangianObjective_eq_facilityLocationLagrangianObjective
                    (m := m) (n := n) c f lam v)
        _ =
            ((facility_location_lagrangian_relaxation_value c f
                (fun i ↦
                  facilityLocationSplitMultiplierPos (m := m) lam i -
                    facilityLocationSplitMultiplierNeg (m := m) lam i)
                xy.2 xy.1 : ℝ) : EReal) := by
              rw [hvUnflatten]

/-- The reindexed split LP objective image is exactly the
facility-location LP objective image after embedding real objective values into `EReal`. -/
private lemma facilityLocationFinLpObjectiveImage_eq
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    Set.image
        (fun v : Fin (m * n + n) → ℝ ↦
          ((dotProduct
              ((flatObjective (m := m) (n := n) c f) ∘
                (facilityLocationFlatVarEquiv m n).symm)
              v : ℝ) : EReal))
        (lagrangian_integer_feasible_set
          (facilityLocationSplitAssignmentMatrixFin m n)
          (facilityLocationSplitAssignmentRhsFin m)
          (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
            (facilityLocationEasyBlockRhsFin m n))) =
      Set.image
        (fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
          ((objective c f xy : ℝ) : EReal))
        lpFeasibleSet := by
  -- The LP feasible-set reindexing and the objective reindexing are already available pointwise,
  -- so the image-set bridge is just a two-sided witness argument.
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨unflatten (m := m) (n := n)
        (v ∘ facilityLocationFlatVarEquiv m n), ?_, ?_⟩
    · exact (facilityLocationFinReindexLpFeasible_iff (m := m) (n := n) (v := v)).1 hv
    · simpa using
        congrArg
          (fun t : ℝ ↦ (t : EReal))
          (facilityLocationFlatObjectiveFin_dotProduct_eq_objective
            (m := m) (n := n) c f v).symm
  · rintro ⟨xy, hxy, rfl⟩
    let v : Fin (m * n + n) → ℝ :=
      flatten (m := m) (n := n) xy ∘
        (facilityLocationFlatVarEquiv m n).symm
    have hvComp :
        v ∘ facilityLocationFlatVarEquiv m n =
          flatten (m := m) (n := n) xy := by
      -- Reindexing forward after reindexing backward is the identity on flat coordinates.
      funext z
      simp [v]
    have hvUnflatten :
        unflatten (m := m) (n := n)
            (v ∘ facilityLocationFlatVarEquiv m n) = xy := by
      -- Flattening then unflattening is the identity on the facility-location coordinates.
      rw [hvComp, unflatten_flatten]
    refine ⟨v, ?_, ?_⟩
    · -- Reflatten the LP-feasible facility-location point and move it to the generic owner.
      refine (facilityLocationFinReindexLpFeasible_iff (m := m) (n := n) (v := v)).2 ?_
      rw [hvUnflatten]
      exact hxy
    · -- The reindexed flat objective computes the same real value on the reflattened point.
      calc
        ((dotProduct
            ((flatObjective (m := m) (n := n) c f) ∘
              (facilityLocationFlatVarEquiv m n).symm)
            v : ℝ) : EReal) =
            ((objective c f
                (unflatten (m := m) (n := n)
                  (v ∘ facilityLocationFlatVarEquiv m n)) : ℝ) : EReal) := by
              exact
                congrArg
                  (fun t : ℝ ↦ (t : EReal))
                  (facilityLocationFlatObjectiveFin_dotProduct_eq_objective
                    (m := m) (n := n) c f v)
        _ = ((objective c f xy : ℝ) : EReal) := by
              rw [hvUnflatten]

/-- The split-row Lagrangian dual over the continuous easy block. -/
private noncomputable def facilityLocationSplitContinuousDualValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) : EReal :=
  sInf
    ((fun lam : Fin (m + m) → ℝ ↦
        lagrangian_relaxation_value
          (facilityLocationSplitAssignmentMatrixFin m n)
          (facilityLocationSplitAssignmentRhsFin m)
          ((flatObjective (m := m) (n := n) c f) ∘
            (facilityLocationFlatVarEquiv m n).symm)
          (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
            (facilityLocationEasyBlockRhsFin m n))
          lam) ''
      Set.Ici (0 : Fin (m + m) → ℝ))

/-- `facilityLocationSplitContinuousDualValue c f` unfolds to the
infimum of the split-row relaxation values over all nonnegative split multipliers. -/
private theorem facilityLocationSplitContinuousDualValue_eq_sInf
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    facilityLocationSplitContinuousDualValue (m := m) (n := n) c f =
      sInf
        ((fun lam : Fin (m + m) → ℝ ↦
            lagrangian_relaxation_value
              (facilityLocationSplitAssignmentMatrixFin m n)
              (facilityLocationSplitAssignmentRhsFin m)
              ((flatObjective (m := m) (n := n) c f) ∘
                (facilityLocationFlatVarEquiv m n).symm)
              (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
                (facilityLocationEasyBlockRhsFin m n))
              lam) ''
          Set.Ici (0 : Fin (m + m) → ℝ)) :=
  rfl

/-- When `Fin n` is nonempty, the LP relaxation has a canonical
feasible point obtained by opening one facility and assigning every customer to it. -/
private lemma lpFeasibleSet_nonempty
    [Nonempty (Fin n)] :
    Set.Nonempty (lpFeasibleSet (m := m) (n := n)) := by
  classical
  let j₀ : Fin n := Classical.choice ‹Nonempty (Fin n)›
  refine ⟨(fun _ j ↦ if j = j₀ then 1 else 0, fun j ↦ if j = j₀ then 1 else 0), ?_⟩
  rw [mem_lpFeasibleSet_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj]
  · intro i j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj]
  · intro j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj]
  · intro j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj]

/-- The split-row continuous dual equals the numbered LP value. With at least one facility the
stacked primal is feasible, and with no facilities its dual is feasible. -/
private lemma facilityLocationSplitContinuousDualValue_eq_lpValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    facilityLocationSplitContinuousDualValue (m := m) (n := n) c f =
      integer_program_value
        (facilityLocationSplitAssignmentMatrixFin m n)
        (facilityLocationSplitAssignmentRhsFin m)
        ((flatObjective (m := m) (n := n) c f) ∘
          (facilityLocationFlatVarEquiv m n).symm)
        (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n)) := by
  have h_nonempty :
      Set.Nonempty
          (lagrangian_integer_feasible_set
            (facilityLocationSplitAssignmentMatrixFin m n)
            (facilityLocationSplitAssignmentRhsFin m)
            (primal_feasible_region
              (LinearProgramming.nonnegativePresentationMatrix (facilityLocationEasyBlockMatrixFin m n))
              (LinearProgramming.nonnegativePresentationRhs (facilityLocationEasyBlockRhsFin m n)))) ∨
        Set.Nonempty
          (dual_feasible_region
            ((Matrix.fromRows
                (facilityLocationSplitAssignmentMatrixFin m n)
                (LinearProgramming.nonnegativePresentationMatrix (facilityLocationEasyBlockMatrixFin m n))).submatrix
              finSumFinEquiv.symm (Equiv.refl _))
            ((flatObjective (m := m) (n := n) c f) ∘
              (facilityLocationFlatVarEquiv m n).symm)) := by
    by_cases hnonempty : Nonempty (Fin n)
    · left
      rcases @lpFeasibleSet_nonempty m n hnonempty with ⟨xy, hxy⟩
      have hvComp :
          (flatten (m := m) (n := n) xy ∘
              (facilityLocationFlatVarEquiv m n).symm) ∘
              facilityLocationFlatVarEquiv m n =
            flatten (m := m) (n := n) xy := by
        funext z
        simp
      have hvUnflatten :
          unflatten (m := m) (n := n)
              ((flatten (m := m) (n := n) xy ∘
                  (facilityLocationFlatVarEquiv m n).symm) ∘
                facilityLocationFlatVarEquiv m n) = xy := by
        rw [hvComp, unflatten_flatten]
      refine ⟨flatten (m := m) (n := n) xy ∘
          (facilityLocationFlatVarEquiv m n).symm, ?_⟩
      rw [mem_lagrangian_integer_feasible_set_iff]
      refine ⟨?_, ?_⟩
      · rw [LinearProgramming.nonnegativePresentation_eq]
        refine (facilityLocationFinReindexLagrangianFeasible_iff
          (m := m) (n := n)
          (v := flatten (m := m) (n := n) xy ∘
            (facilityLocationFlatVarEquiv m n).symm)).2 ?_
        rw [hvUnflatten]
        exact
          mem_lagrangianFeasibleSet_of_mem_lp hxy
      · have hvLp :
            flatten (m := m) (n := n) xy ∘
                (facilityLocationFlatVarEquiv m n).symm ∈
              lagrangian_integer_feasible_set
                (facilityLocationSplitAssignmentMatrixFin m n)
                (facilityLocationSplitAssignmentRhsFin m)
                (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
                  (facilityLocationEasyBlockRhsFin m n)) := by
          refine (facilityLocationFinReindexLpFeasible_iff
            (m := m) (n := n)
            (v := flatten (m := m) (n := n) xy ∘
              (facilityLocationFlatVarEquiv m n).symm)).2 ?_
          rw [hvUnflatten]
          exact hxy
        exact hvLp.2
    · right
      have hn0 : n = 0 := by
        cases n with
        | zero =>
            rfl
        | succ n' =>
            exfalso
            exact hnonempty ⟨0⟩
      subst hn0
      refine ⟨0, ?_⟩
      rw [mem_dual_feasible_region_iff]
      refine ⟨?_, ?_⟩
      · ext j
        exact Fin.elim0 j
      · intro r
        simp
  rw [facilityLocationSplitContinuousDualValue_eq_sInf]
  rw [← LinearProgramming.nonnegativePresentation_eq (facilityLocationEasyBlockMatrixFin m n)
    (facilityLocationEasyBlockRhsFin m n)]
  simpa only [LinearProgramming.polyhedralLagrangianDualValue_eq_sInf] using
    LinearProgramming.polyhedralLagrangianDualValue_eq_integerProgramValue
      (A₁ := facilityLocationSplitAssignmentMatrixFin m n)
      (b₁ := facilityLocationSplitAssignmentRhsFin m)
      (c := ((flatObjective (m := m) (n := n) c f) ∘
        (facilityLocationFlatVarEquiv m n).symm))
      (C := LinearProgramming.nonnegativePresentationMatrix (facilityLocationEasyBlockMatrixFin m n))
      (d := LinearProgramming.nonnegativePresentationRhs (facilityLocationEasyBlockRhsFin m n))
      h_nonempty

/-- Each reindexed split Lagrangian relaxation value over
`conv(IntegerHull.points Q)` is exactly the unrestricted facility-location relaxation
value at the difference multiplier `μ - ν`. -/
private lemma splitFinLagrangianRelaxationValue_eq_uncapacitatedRelaxationValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ)
    (lam : Fin (m + m) → ℝ) :
    lagrangian_relaxation_value
        (facilityLocationSplitAssignmentMatrixFin m n)
        (facilityLocationSplitAssignmentRhsFin m)
        ((flatObjective (m := m) (n := n) c f) ∘
          (facilityLocationFlatVarEquiv m n).symm)
        (convexHull ℝ
          (IntegerHull.points (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
            (facilityLocationEasyBlockRhsFin m n))))
        lam =
      ((lagrangianValue c f
          (fun i ↦
            facilityLocationSplitMultiplierPos (m := m) lam i -
              facilityLocationSplitMultiplierNeg (m := m) lam i) : ℝ) : EReal) :=
by
  let lamDiff : Fin m → ℝ := fun i ↦
    facilityLocationSplitMultiplierPos (m := m) lam i -
      facilityLocationSplitMultiplierNeg (m := m) lam i
  let Q :
      Set (Fin (m * n + n) → ℝ) :=
    convexHull ℝ
      (IntegerHull.points (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
        (facilityLocationEasyBlockRhsFin m n)))
  rw [lagrangian_relaxation_value_eq_sSup,
    lagrangianValue_eq_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨v, hvQ, rfl⟩
    have hvEasy :
        v ∈ nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n) := by
      refine convexHull_min ?_ facilityLocationEasyBlockFin_convex hvQ
      intro x hx
      exact (IntegerHull.mem_points_iff.mp hx).1
    have hvLag :
        unflatten (m := m) (n := n)
            (v ∘ facilityLocationFlatVarEquiv m n) ∈
          lagrangianFeasibleSet :=
      (facilityLocationFinReindexLagrangianFeasible_iff (m := m) (n := n) (v := v)).1 hvEasy
    have hBdd :
        BddAbove
          ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
              facility_location_lagrangian_relaxation_value c f lamDiff xy.2 xy.1) ''
            lagrangianFeasibleSet) := by
      refine ⟨(∑ j, max (facility_location_reduced_profit c f lamDiff j) 0) + ∑ i, lamDiff i, ?_⟩
      rintro _ ⟨xy, hxy, rfl⟩
      exact relaxationPointValue_le_closedForm (m := m) (n := n) c f lamDiff hxy
    have hcandidate :
        facility_location_lagrangian_relaxation_value c f lamDiff
            (unflatten (m := m) (n := n)
              (v ∘ facilityLocationFlatVarEquiv m n)).2
            (unflatten (m := m) (n := n)
              (v ∘ facilityLocationFlatVarEquiv m n)).1 ≤
          lagrangianValue c f lamDiff := by
      rw [lagrangianValue_eq_sSup]
      exact le_csSup hBdd ⟨_, hvLag, rfl⟩
    calc
      ((dotProduct
          ((flatObjective (m := m) (n := n) c f) ∘
            (facilityLocationFlatVarEquiv m n).symm)
          v +
        dotProduct lam
          (facilityLocationSplitAssignmentRhsFin m -
            Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v) : ℝ) : EReal) =
          ((facility_location_lagrangian_relaxation_value c f lamDiff
              (unflatten (m := m) (n := n)
                (v ∘ facilityLocationFlatVarEquiv m n)).2
              (unflatten (m := m) (n := n)
                (v ∘ facilityLocationFlatVarEquiv m n)).1 : ℝ) : EReal) := by
            exact
              congrArg
                (fun t : ℝ ↦ (t : EReal))
                (splitFinLagrangianObjective_eq_facilityLocationLagrangianObjective
                  (m := m) (n := n) c f lam v)
      _ ≤ ((lagrangianValue c f lamDiff : ℝ) :
            EReal) := by
            exact_mod_cast hcandidate
  · let v :
        Fin (m * n + n) → ℝ :=
      flatten (m := m) (n := n)
          (lagrangian_relaxation_solution c f lamDiff) ∘
        (facilityLocationFlatVarEquiv m n).symm
    have hvPure :
        v ∈ IntegerHull.points (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n)) := by
      simpa [lamDiff, v] using
        lagrangianSolution_flattenFin_mem_pureIntegerPoints (m := m) (n := n) c f lamDiff
    refine le_sSup ?_
    refine ⟨v, subset_convexHull ℝ _ hvPure, ?_⟩
    have hvComp :
        v ∘ facilityLocationFlatVarEquiv m n =
          flatten (m := m) (n := n)
            (lagrangian_relaxation_solution c f lamDiff) := by
      funext z
      simp [v]
    have hvUnflatten :
        unflatten (m := m) (n := n)
            (v ∘ facilityLocationFlatVarEquiv m n) =
          lagrangian_relaxation_solution c f lamDiff := by
      rw [hvComp, unflatten_flatten]
    calc
      ((dotProduct
          ((flatObjective (m := m) (n := n) c f) ∘
            (facilityLocationFlatVarEquiv m n).symm)
          v +
        dotProduct lam
          (facilityLocationSplitAssignmentRhsFin m -
            Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v) : ℝ) : EReal) =
          ((facility_location_lagrangian_relaxation_value c f lamDiff
              (unflatten (m := m) (n := n)
                (v ∘ facilityLocationFlatVarEquiv m n)).2
              (unflatten (m := m) (n := n)
                (v ∘ facilityLocationFlatVarEquiv m n)).1 : ℝ) : EReal) := by
            exact
              congrArg
                (fun t : ℝ ↦ (t : EReal))
                (splitFinLagrangianObjective_eq_facilityLocationLagrangianObjective
                  (m := m) (n := n) c f lam v)
      _ =
          ((facility_location_lagrangian_relaxation_value c f lamDiff
              (lagrangian_relaxation_solution c f lamDiff).2
              (lagrangian_relaxation_solution c f lamDiff).1 : ℝ) : EReal) := by
            rw [hvUnflatten]
      _ =
          ((lagrangianValue c f lamDiff : ℝ) :
            EReal) := by
            exact
              congrArg
                (fun t : ℝ ↦ (t : EReal))
                (lagrangianSolution_attainsValue
                  (m := m) (n := n) c f lamDiff)

/-- Every LP-feasible point has objective value bounded above by the
relaxation value at `λ = 0`, so the LP image set is bounded above in `WithBot ℝ`. -/
lemma lpObjectiveImage_bddAbove
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    BddAbove
      ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
          ((objective c f xy : ℝ) : WithBot ℝ)) ''
        lpFeasibleSet) :=
by
  refine ⟨((lagrangianValue c f 0 : ℝ) :
    WithBot ℝ), ?_⟩
  rintro _ ⟨xy, hxy, rfl⟩
  have hreal :
      objective c f xy ≤
        lagrangianValue c f 0 := by
    -- On LP-feasible points the Lagrangian penalty vanishes, and the `λ = 0` relaxation value is
    -- exactly the closed-form Lagrangian upper bound.
    rw [← lagrangianObjective_eq_objective_of_mem_lp (m := m) (n := n) c f 0 hxy]
    rw [lagrangianValue_eq]
    exact
      relaxationPointValue_le_closedForm (m := m) (n := n) c f 0
        (mem_lagrangianFeasibleSet_of_mem_lp hxy)
  exact
    (show ((objective c f xy : ℝ) : WithBot ℝ) ≤
        ((lagrangianValue c f 0 : ℝ) : WithBot ℝ) by
      exact_mod_cast hreal)

/-- The reindexed split LP value is exactly the LP value after
embedding `WithBot ℝ` into `EReal`. -/
private lemma splitFinLpValue_eq_uncapacitatedLpValue
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    integer_program_value
        (facilityLocationSplitAssignmentMatrixFin m n)
        (facilityLocationSplitAssignmentRhsFin m)
        ((flatObjective (m := m) (n := n) c f) ∘
          (facilityLocationFlatVarEquiv m n).symm)
        (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n)) =
      EReal.withBotRealEmbedding (lpValueWithBot c f) :=
by
  let SW : Set (WithBot ℝ) :=
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        ((objective c f xy : ℝ) : WithBot ℝ)) ''
      lpFeasibleSet)
  let SE : Set EReal :=
    ((fun xy : (Fin m → Fin n → ℝ) × (Fin n → ℝ) ↦
        ((objective c f xy : ℝ) : EReal)) ''
      lpFeasibleSet)
  rw [integer_program_value_eq_sSup, lpValueWithBot_eq_sSup]
  have hImage :
      ((fun v : Fin (m * n + n) → ℝ ↦
          ((dotProduct
              ((flatObjective (m := m) (n := n) c f) ∘
                (facilityLocationFlatVarEquiv m n).symm)
              v : ℝ) : EReal)) ''
        lagrangian_integer_feasible_set
          (facilityLocationSplitAssignmentMatrixFin m n)
          (facilityLocationSplitAssignmentRhsFin m)
          (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
            (facilityLocationEasyBlockRhsFin m n))) =
        EReal.withBotRealEmbedding '' SW := by
    calc
      ((fun v : Fin (m * n + n) → ℝ ↦
          ((dotProduct
              ((flatObjective (m := m) (n := n) c f) ∘
                (facilityLocationFlatVarEquiv m n).symm)
              v : ℝ) : EReal)) ''
        lagrangian_integer_feasible_set
          (facilityLocationSplitAssignmentMatrixFin m n)
          (facilityLocationSplitAssignmentRhsFin m)
          (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
            (facilityLocationEasyBlockRhsFin m n))) =
          SE := facilityLocationFinLpObjectiveImage_eq (m := m) (n := n) c f
      _ = EReal.withBotRealEmbedding '' SW := by
          ext z
          constructor
          · rintro ⟨xy, hxy, rfl⟩
            refine ⟨((objective c f xy : ℝ) : WithBot ℝ), ?_, ?_⟩
            · exact ⟨xy, hxy, rfl⟩
            · simp
          · rintro ⟨w, hw, rfl⟩
            rcases hw with ⟨xy, hxy, rfl⟩
            exact ⟨xy, hxy, by simp⟩
  rw [hImage]
  by_cases hSW : SW.Nonempty
  · exact (EReal.withBotRealEmbedding_csSup (S := SW) hSW
      (lpObjectiveImage_bddAbove (m := m) (n := n) c f)).symm
  · have hEmpty : SW = ∅ := Set.not_nonempty_iff_eq_empty.mp hSW
    simp [SW, hEmpty]

/-- Once the split-row model is transported from the
sum-type ambient space to an explicit `Fin (m * n + n)` ambient space, LP strong duality on the
continuous easy block yields the missing inequality `z_LD ≤ z_LP`. -/
private lemma lagrangianDualValue_le_lpValueWithBot
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    lagrangianDualValue c f ≤
      lpValueWithBot c f :=
by
  apply EReal.withBotRealEmbedding.le_iff_le.mp
  let A₁ := facilityLocationSplitAssignmentMatrixFin m n
  let b₁ := facilityLocationSplitAssignmentRhsFin m
  let c₁ := ((flatObjective (m := m) (n := n) c f) ∘
    (facilityLocationFlatVarEquiv m n).symm)
  have hDualLe :
      EReal.withBotRealEmbedding (lagrangianDualValue c f) ≤
        facilityLocationSplitContinuousDualValue (m := m) (n := n) c f := by
    rw [facilityLocationSplitContinuousDualValue_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨lam, hlam, rfl⟩
    let lamDiff : Fin m → ℝ := fun i ↦
      facilityLocationSplitMultiplierPos (m := m) lam i -
        facilityLocationSplitMultiplierNeg (m := m) lam i
    let v :
        Fin (m * n + n) → ℝ :=
      flatten (m := m) (n := n)
          (lagrangian_relaxation_solution c f lamDiff) ∘
        (facilityLocationFlatVarEquiv m n).symm
    have hCurrent :
        lagrangianDualValue c f ≤
          (((lagrangianValue c f lamDiff : ℝ) :
            WithBot ℝ)) := by
      rw [lagrangianDualValue_eq_sInf]
      have hmem :
          (((lagrangianValue c f lamDiff : ℝ) :
            WithBot ℝ)) ∈
            Set.range (fun lam : Fin m → ℝ ↦
              ((lagrangianValue c f lam : ℝ) :
                WithBot ℝ)) := ⟨lamDiff, rfl⟩
      exact csInf_le (OrderBot.bddBelow _) hmem
    have hAttain :
        ((lagrangianValue c f lamDiff : ℝ) : EReal) ≤
          lagrangian_relaxation_value A₁ b₁ c₁
            (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
              (facilityLocationEasyBlockRhsFin m n))
            lam := by
      rw [lagrangian_relaxation_value_eq_sSup]
      refine le_sSup ?_
      refine ⟨v, ?_, ?_⟩
      · exact (IntegerHull.mem_points_iff.mp
          (lagrangianSolution_flattenFin_mem_pureIntegerPoints
            (m := m) (n := n) c f lamDiff)).1
      · have hvComp :
            v ∘ facilityLocationFlatVarEquiv m n =
              flatten (m := m) (n := n)
                (lagrangian_relaxation_solution c f lamDiff) := by
          funext z
          simp [v]
        have hvUnflatten :
            unflatten (m := m) (n := n)
                (v ∘ facilityLocationFlatVarEquiv m n) =
              lagrangian_relaxation_solution c f lamDiff := by
          rw [hvComp, unflatten_flatten]
        calc
          ((dotProduct
              ((flatObjective (m := m) (n := n) c f) ∘
                (facilityLocationFlatVarEquiv m n).symm)
              v +
            dotProduct lam
              (facilityLocationSplitAssignmentRhsFin m -
                Matrix.mulVec (facilityLocationSplitAssignmentMatrixFin m n) v) : ℝ) : EReal) =
              ((facility_location_lagrangian_relaxation_value c f lamDiff
                  (unflatten (m := m) (n := n)
                    (v ∘ facilityLocationFlatVarEquiv m n)).2
                  (unflatten (m := m) (n := n)
                    (v ∘ facilityLocationFlatVarEquiv m n)).1 : ℝ) : EReal) := by
                exact
                  congrArg
                    (fun t : ℝ ↦ (t : EReal))
                    (splitFinLagrangianObjective_eq_facilityLocationLagrangianObjective
                      (m := m) (n := n) c f lam v)
          _ =
              ((facility_location_lagrangian_relaxation_value c f lamDiff
                  (lagrangian_relaxation_solution c f lamDiff).2
                  (lagrangian_relaxation_solution c f lamDiff).1 : ℝ) : EReal) := by
                rw [hvUnflatten]
          _ =
              ((lagrangianValue c f lamDiff : ℝ) :
                EReal) := by
                exact
                  congrArg
                    (fun t : ℝ ↦ (t : EReal))
                    (lagrangianSolution_attainsValue
                      (m := m) (n := n) c f lamDiff)
    calc
      EReal.withBotRealEmbedding (lagrangianDualValue c f) ≤
          ((lagrangianValue c f lamDiff : ℝ) :
            EReal) := by
            simpa [lamDiff] using EReal.withBotRealEmbedding.monotone hCurrent
      _ ≤ lagrangian_relaxation_value A₁ b₁ c₁
            (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
              (facilityLocationEasyBlockRhsFin m n))
            lam := hAttain
  calc
    EReal.withBotRealEmbedding (lagrangianDualValue c f) ≤
        facilityLocationSplitContinuousDualValue (m := m) (n := n) c f := hDualLe
    _ = integer_program_value A₁ b₁ c₁
        (nonnegativePolyhedronLe (facilityLocationEasyBlockMatrixFin m n)
          (facilityLocationEasyBlockRhsFin m n)) := by
          simpa [A₁, b₁, c₁] using
            facilityLocationSplitContinuousDualValue_eq_lpValue (m := m) (n := n) c f
    _ = EReal.withBotRealEmbedding (lpValueWithBot c f) := by
      simpa [A₁, b₁, c₁] using
        splitFinLpValue_eq_uncapacitatedLpValue (m := m) (n := n) c f

/-- The infimum of the continuous facility-location Lagrangian relaxation values over all real
assignment multipliers equals the LP relaxation supremum in `WithBot ℝ`. -/
theorem lagrangianDualValue_eq_lpValueWithBot
    (c : Fin m → Fin n → ℝ)
    (f : Fin n → ℝ) :
    lagrangianDualValue c f =
      lpValueWithBot c f := by
  exact le_antisymm
    (lagrangianDualValue_le_lpValueWithBot c f)
    (lpValueWithBot_le_lagrangianDualValue c f)

end UncapacitatedFacilityLocation.Relaxation
