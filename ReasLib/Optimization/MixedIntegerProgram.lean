/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.FeasibleRegion
public import ReasLib.Optimization.MixedInteger

/-!
# Mixed-integer linear programs and their LP relaxations

A mixed-integer linear program maximizes a linear objective over
nonnegative integer and real variable blocks subject to linear
inequalities. Dropping the integrality constraint gives its linear
programming relaxation. Any optimal solution of the relaxation bounds the
mixed-integer objective from above. If its integer block is integral, it
also solves the original program and attains the same value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 1.1.
-/

open scoped Matrix MixedIntegerNotation IntegerVectorNotation

@[expose] public section

section Definition12

variable {m n p : ℕ}

/-- A mixed integer linear program is the optimization problem
`max c x + h y` subject to `A x + G y ≤ b`, `x ∈ ℤ_+^n`, `y ∈ ℝ_+^p`. -/
structure MixedIntegerLinearProgram (m n p : ℕ) where
  integerMatrix : Matrix (Fin m) (Fin n) ℝ
  continuousMatrix : Matrix (Fin m) (Fin p) ℝ
  rhs : Fin m → ℝ
  integerObjective : Fin n → ℝ
  continuousObjective : Fin p → ℝ

namespace MixedIntegerLinearProgram

/-- Construct a mixed integer linear program from its coefficient and objective data. -/
def ofCoefficients
    (integerMatrix : Matrix (Fin m) (Fin n) ℝ)
    (continuousMatrix : Matrix (Fin m) (Fin p) ℝ)
    (rhs : Fin m → ℝ)
    (integerObjective : Fin n → ℝ)
    (continuousObjective : Fin p → ℝ) :
    MixedIntegerLinearProgram m n p :=
  { integerMatrix := integerMatrix
    continuousMatrix := continuousMatrix
    rhs := rhs
    integerObjective := integerObjective
    continuousObjective := continuousObjective }

/-- The nonnegative real relaxation cut out by the mixed linear inequalities of `P`. -/
def lpRelaxation (P : MixedIntegerLinearProgram m n p) : Set (MixedRealPoint n p) :=
  lp_relaxation_feasible_set P.integerMatrix P.continuousMatrix P.rhs

/-- `P.lpRelaxation` is the canonical LP-relaxation feasible set attached to the coefficient data
of `P`. -/
theorem lpRelaxation_eq_lp_relaxation_feasible_set
    (P : MixedIntegerLinearProgram m n p) :
    P.lpRelaxation = lp_relaxation_feasible_set P.integerMatrix P.continuousMatrix P.rhs := rfl

/-- The feasible set of `P`, called its mixed integer linear set, consists of
the mixed-integer points in the nonnegative relaxation `P.lpRelaxation`. -/
def feasibleSet (P : MixedIntegerLinearProgram m n p) : Set (MixedRealPoint n p) :=
  milp_feasible_set P.integerMatrix P.continuousMatrix P.rhs

/-- `P.feasibleSet` is the canonical mixed-integer feasible set cut out by the coefficient data of
`P`. -/
theorem feasibleSet_eq_milp_feasible_set
    (P : MixedIntegerLinearProgram m n p) :
    P.feasibleSet = milp_feasible_set P.integerMatrix P.continuousMatrix P.rhs := rfl

/-- The objective function `(x, y) ↦ c x + h y` of `P`. -/
def objectiveValue (P : MixedIntegerLinearProgram m n p) : MixedRealPoint n p → ℝ :=
  mixed_linear_objective P.integerObjective P.continuousObjective

/-- The set of objective values attained by feasible points of `P`. -/
def objectiveValues (P : MixedIntegerLinearProgram m n p) : Set ℝ :=
  P.objectiveValue '' P.feasibleSet

/-- Membership in `P.lpRelaxation` is exactly the mixed system `A x + G y ≤ b` together with
coordinatewise nonnegativity of the integer and continuous blocks. -/
theorem mem_lpRelaxation_iff
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    xy ∈ P.lpRelaxation ↔
      P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
        0 ≤ xy.1 ∧ 0 ≤ xy.2 := by
  simpa [lpRelaxation] using
    (mem_lp_relaxation_feasible_set_iff :
      xy ∈ lp_relaxation_feasible_set P.integerMatrix P.continuousMatrix P.rhs ↔
        P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
          0 ≤ xy.1 ∧ 0 ≤ xy.2)

/-- Membership in `P.feasibleSet` is exactly the mixed system `A x + G y ≤ b` together with
coordinatewise nonnegativity and membership in the canonical mixed lattice `ℤ^n × ℝ^p`. -/
theorem mem_feasibleSet_iff_mem_mixed_integer_lattice
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    xy ∈ P.feasibleSet ↔
      P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ xy ∈ (ℤ^n×ℝ^p) := by
  simpa [feasibleSet] using
    (mem_milp_feasible_set_iff_mem_mixed_integer_lattice :
      xy ∈ milp_feasible_set P.integerMatrix P.continuousMatrix P.rhs ↔
        P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
          0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ xy ∈ (ℤ^n×ℝ^p))

/-- Membership in `P.feasibleSet` is exactly the mixed system `A x + G y ≤ b` together with
coordinatewise integrality of `x` and coordinatewise nonnegativity of `x` and `y`. -/
theorem mem_feasibleSet_iff
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    xy ∈ P.feasibleSet ↔
      P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ ∀ j : Fin n, ∃ z : ℤ, xy.1 j = (z : ℝ) := by
  simpa [feasibleSet] using
    (mem_milp_feasible_set_iff :
      xy ∈ milp_feasible_set P.integerMatrix P.continuousMatrix P.rhs ↔
        P.integerMatrix *ᵥ xy.1 + P.continuousMatrix *ᵥ xy.2 ≤ P.rhs ∧
          0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ ∀ j : Fin n, ∃ z : ℤ, xy.1 j = (z : ℝ))

/-- The mixed-integer feasible set of `P` is contained in the LP relaxation of `P`. -/
theorem feasibleSet_subset_lpRelaxation
    (P : MixedIntegerLinearProgram m n p) :
    P.feasibleSet ⊆ P.lpRelaxation := by
  exact milp_feasible_set_subset_lp_relaxation_feasible_set
    P.integerMatrix P.continuousMatrix P.rhs

/-- Every feasible point of `P` lies in the canonical mixed-integer lattice `ℤ^n × ℝ^p`. -/
theorem feasibleSet_subset_mixed_integer_lattice
    (P : MixedIntegerLinearProgram m n p) :
    P.feasibleSet ⊆ (ℤ^n×ℝ^p) := by
  exact milp_feasible_set_subset_mixed_integer_lattice
    P.integerMatrix P.continuousMatrix P.rhs

/-- Unfolding equation for the objective function of `P`. -/
theorem objectiveValue_def
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    P.objectiveValue xy =
      P.integerObjective ⬝ᵥ xy.1 + P.continuousObjective ⬝ᵥ xy.2 := by
  simpa [objectiveValue] using
    mixed_linear_objective_def P.integerObjective P.continuousObjective xy

/-- Membership in `P.objectiveValues` means that the value is attained at some feasible point. -/
theorem mem_objectiveValues_iff
    (P : MixedIntegerLinearProgram m n p)
    (z : ℝ) :
    z ∈ P.objectiveValues ↔ ∃ xy ∈ P.feasibleSet, P.objectiveValue xy = z :=
  Iff.rfl



/-- The set of objective values attained on the LP relaxation of `P`. -/
def lpRelaxationObjectiveValues (P : MixedIntegerLinearProgram m n p) : Set ℝ :=
  P.objectiveValue '' P.lpRelaxation

/-- Unfolding equation for `P.lpRelaxationObjectiveValues`. -/
theorem lpRelaxationObjectiveValues_def
    (P : MixedIntegerLinearProgram m n p) :
    P.lpRelaxationObjectiveValues = P.objectiveValue '' P.lpRelaxation :=
  rfl

/-- Membership in `P.lpRelaxationObjectiveValues` means that the value is attained at some point of the LP relaxation. -/
theorem mem_lpRelaxationObjectiveValues_iff
    (P : MixedIntegerLinearProgram m n p)
    (z : ℝ) :
    z ∈ P.lpRelaxationObjectiveValues ↔ ∃ xy ∈ P.lpRelaxation, P.objectiveValue xy = z :=
  Iff.rfl

/-- A candidate mixed point is MILP-optimal when it is feasible for `P` and its objective value is the greatest value attained on `P.feasibleSet`. -/
def isOptimalSolution
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) : Prop :=
  xy ∈ P.feasibleSet ∧ IsGreatest P.objectiveValues (P.objectiveValue xy)

/-- The MILP optimality predicate unfolds to feasibility in `P.feasibleSet` together with `IsGreatest` for the attained objective value. -/
theorem isOptimalSolution_iff
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    P.isOptimalSolution xy ↔
      xy ∈ P.feasibleSet ∧ IsGreatest P.objectiveValues (P.objectiveValue xy) :=
  Iff.rfl

namespace isOptimalSolution

/-- An MILP-optimal mixed point is feasible for `P`. -/
theorem mem_feasibleSet
    {P : MixedIntegerLinearProgram m n p}
    {xy : MixedRealPoint n p}
    (hxy : P.isOptimalSolution xy) :
    xy ∈ P.feasibleSet :=
  hxy.1

/-- An MILP-optimal mixed point attains the greatest element of `P.objectiveValues`. -/
theorem objectiveIsGreatest
    {P : MixedIntegerLinearProgram m n p}
    {xy : MixedRealPoint n p}
    (hxy : P.isOptimalSolution xy) :
    IsGreatest P.objectiveValues (P.objectiveValue xy) :=
  hxy.2

end isOptimalSolution

/-- An MILP has an optimal solution when a feasible point attains the greatest objective value. -/
def hasOptimalSolution
    (P : MixedIntegerLinearProgram m n p) : Prop :=
  ∃ xy, P.isOptimalSolution xy

/-- Unfolding characterization of existence of an MILP optimal solution. -/
theorem hasOptimalSolution_iff
    (P : MixedIntegerLinearProgram m n p) :
    P.hasOptimalSolution ↔ ∃ xy, P.isOptimalSolution xy :=
  Iff.rfl

/-- A candidate mixed point is LP-relaxation-optimal when it is feasible for `P.lpRelaxation` and its objective value is greatest there. -/
def isLpRelaxationOptimalSolution
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) : Prop :=
  xy ∈ P.lpRelaxation ∧
    IsGreatest P.lpRelaxationObjectiveValues (P.objectiveValue xy)

/-- The LP-relaxation optimality predicate unfolds to relaxation feasibility together with greatestness of the attained value. -/
theorem isLpRelaxationOptimalSolution_iff
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    P.isLpRelaxationOptimalSolution xy ↔
      xy ∈ P.lpRelaxation ∧
        IsGreatest P.lpRelaxationObjectiveValues (P.objectiveValue xy) :=
  Iff.rfl

namespace isLpRelaxationOptimalSolution

/-- An LP-relaxation-optimal mixed point belongs to `P.lpRelaxation`. -/
theorem mem_lpRelaxation
    {P : MixedIntegerLinearProgram m n p}
    {xy : MixedRealPoint n p}
    (hxy : P.isLpRelaxationOptimalSolution xy) :
    xy ∈ P.lpRelaxation :=
  hxy.1

/-- An LP-relaxation-optimal mixed point attains the greatest value on `P.lpRelaxationObjectiveValues`. -/
theorem objectiveIsGreatest
    {P : MixedIntegerLinearProgram m n p}
    {xy : MixedRealPoint n p}
    (hxy : P.isLpRelaxationOptimalSolution xy) :
    IsGreatest P.lpRelaxationObjectiveValues (P.objectiveValue xy) :=
  hxy.2

end isLpRelaxationOptimalSolution

/-- The LP relaxation has an optimal solution when a relaxation-feasible point attains the greatest value. -/
def lpRelaxationHasOptimalSolution
    (P : MixedIntegerLinearProgram m n p) : Prop :=
  ∃ xy, P.isLpRelaxationOptimalSolution xy

/-- Unfolding characterization of existence of an LP-relaxation optimal solution. -/
theorem lpRelaxationHasOptimalSolution_iff
    (P : MixedIntegerLinearProgram m n p) :
    P.lpRelaxationHasOptimalSolution ↔
      ∃ xy, P.isLpRelaxationOptimalSolution xy :=
  Iff.rfl

/-- Every MILP-feasible point has objective value at most an LP-relaxation optimum. -/
theorem objectiveValue_le_of_mem_feasibleSet_of_isLpRelaxationOptimalSolution
    (P : MixedIntegerLinearProgram m n p)
    {xy xy0 : MixedRealPoint n p}
    (hxy_feasible : xy ∈ P.feasibleSet)
    (h_lp_opt : P.isLpRelaxationOptimalSolution xy0) :
    P.objectiveValue xy ≤ P.objectiveValue xy0 := by
  exact h_lp_opt.objectiveIsGreatest.2
    ⟨xy, P.feasibleSet_subset_lpRelaxation hxy_feasible, rfl⟩

/-- A greatest MILP objective value is bounded by any greatest LP-relaxation objective value. -/
theorem milpValue_le_lpRelaxationValue
    (P : MixedIntegerLinearProgram m n p)
    {zStar z0 : ℝ}
    (h_milp_opt : IsGreatest P.objectiveValues zStar)
    (h_lp_opt : IsGreatest P.lpRelaxationObjectiveValues z0) :
    zStar ≤ z0 := by
  rcases h_milp_opt.1 with ⟨xy, hxy_feasible, rfl⟩
  exact h_lp_opt.2 ⟨xy, P.feasibleSet_subset_lpRelaxation hxy_feasible, rfl⟩

/-- LP-relaxation feasibility plus integral integer coordinates implies MILP feasibility. -/
lemma mem_feasibleSet_of_mem_lpRelaxation_of_integral
    (P : MixedIntegerLinearProgram m n p)
    (x0 : Fin n → ℝ)
    (y0 : Fin p → ℝ)
    (h_lp_feasible : (x0, y0) ∈ P.lpRelaxation)
    (hx0_integral : x0 ∈ ℤ^n) :
    (x0, y0) ∈ P.feasibleSet := by
  rcases (P.mem_lpRelaxation_iff (x0, y0)).mp h_lp_feasible with
    ⟨hineq, hx0_nonneg, hy0_nonneg⟩
  have h_mixed_integer : (x0, y0) ∈ (ℤ^n×ℝ^p) := by
    exact (mem_mixed_integer_lattice_iff).2 hx0_integral
  exact (P.mem_feasibleSet_iff_mem_mixed_integer_lattice (x0, y0)).2
    ⟨hineq, hx0_nonneg, hy0_nonneg, h_mixed_integer⟩

/-- LP-relaxation greatestness transports to MILP objective values at a MILP-feasible point. -/
lemma objectiveIsGreatest_of_mem_feasibleSet_of_isLpRelaxationOptimalSolution
    (P : MixedIntegerLinearProgram m n p)
    {xy0 : MixedRealPoint n p}
    (hxy0_feasible : xy0 ∈ P.feasibleSet)
    (h_lp_opt : P.isLpRelaxationOptimalSolution xy0) :
    IsGreatest P.objectiveValues (P.objectiveValue xy0) := by
  refine ⟨?_, ?_⟩
  · exact ⟨xy0, hxy0_feasible, rfl⟩
  · rintro z ⟨xy, hxy_feasible, rfl⟩
    exact h_lp_opt.objectiveIsGreatest.2
      ⟨xy, P.feasibleSet_subset_lpRelaxation hxy_feasible, rfl⟩

/-- An integral LP-relaxation optimum is MILP-feasible. -/
theorem milpFeasible_of_integralLpOpt
    (P : MixedIntegerLinearProgram m n p)
    (x0 : Fin n → ℝ)
    (y0 : Fin p → ℝ)
    (h_lp_opt : P.isLpRelaxationOptimalSolution (x0, y0))
    (hx0_integral : x0 ∈ ℤ^n) :
    (x0, y0) ∈ P.feasibleSet :=
  mem_feasibleSet_of_mem_lpRelaxation_of_integral
    P x0 y0 h_lp_opt.mem_lpRelaxation hx0_integral

/-- An LP-relaxation optimum with integral integer coordinates is MILP-optimal. -/
theorem milpOptimal_of_integralLpOpt
    (P : MixedIntegerLinearProgram m n p)
    (x0 : Fin n → ℝ)
    (y0 : Fin p → ℝ)
    (h_lp_opt : P.isLpRelaxationOptimalSolution (x0, y0))
    (hx0_integral : x0 ∈ ℤ^n) :
    P.isOptimalSolution (x0, y0) := by
  have h_milp_feasible : (x0, y0) ∈ P.feasibleSet :=
    milpFeasible_of_integralLpOpt P x0 y0 h_lp_opt hx0_integral
  exact ⟨h_milp_feasible,
    objectiveIsGreatest_of_mem_feasibleSet_of_isLpRelaxationOptimalSolution
      P h_milp_feasible h_lp_opt⟩

/-- An integral LP optimum is feasible for the MILP and attains any greatest MILP value. -/
theorem milpFeasible_and_milpValue_eq_of_integralLpOpt
    (P : MixedIntegerLinearProgram m n p)
    (x0 : Fin n → ℝ)
    (y0 : Fin p → ℝ)
    {zStar : ℝ}
    (h_milp_opt : IsGreatest P.objectiveValues zStar)
    (h_lp_opt : P.isLpRelaxationOptimalSolution (x0, y0))
    (hx0_integral : x0 ∈ ℤ^n) :
    (x0, y0) ∈ P.feasibleSet ∧
      zStar = P.objectiveValue (x0, y0) := by
  have h_milp_feasible : (x0, y0) ∈ P.feasibleSet :=
    milpFeasible_of_integralLpOpt P x0 y0 h_lp_opt hx0_integral
  have h_integral_greatest : IsGreatest P.objectiveValues (P.objectiveValue (x0, y0)) :=
    objectiveIsGreatest_of_mem_feasibleSet_of_isLpRelaxationOptimalSolution
      P h_milp_feasible h_lp_opt
  have hzStar_le : zStar ≤ P.objectiveValue (x0, y0) :=
    h_integral_greatest.2 h_milp_opt.1
  have hz0_mem : P.objectiveValue (x0, y0) ∈ P.objectiveValues :=
    ⟨(x0, y0), h_milp_feasible, rfl⟩
  have hz0_le : P.objectiveValue (x0, y0) ≤ zStar :=
    h_milp_opt.2 hz0_mem
  exact ⟨h_milp_feasible, le_antisymm hzStar_le hz0_le⟩

/-- The MILP optimum equals the value attained at an integral LP-relaxation optimum. -/
theorem milpValue_eq_lpRelaxationValue_of_integralLpOpt
    (P : MixedIntegerLinearProgram m n p)
    (x0 : Fin n → ℝ)
    (y0 : Fin p → ℝ)
    {zStar : ℝ}
    (h_milp_opt : IsGreatest P.objectiveValues zStar)
    (h_lp_opt : P.isLpRelaxationOptimalSolution (x0, y0))
    (hx0_integral : x0 ∈ ℤ^n) :
    zStar = P.objectiveValue (x0, y0) :=
  (milpFeasible_and_milpValue_eq_of_integralLpOpt
    P x0 y0 h_milp_opt h_lp_opt hx0_integral).2

end MixedIntegerLinearProgram

end Definition12

end
