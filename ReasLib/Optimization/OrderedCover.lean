/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.PureIntegerLinearProgram
public import ReasLib.Optimization.MixedIntegerProgram
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Ordered-cover linear and integer programs

The ordered-cover model minimizes a linear cost in a shared scalar and a vector
of individual contributions. All coordinates are nonnegative, and the shared
scalar plus each individual contribution must meet its covering bound. The module
characterizes feasible points and attained costs for the continuous, all-integer,
and mixed-integer variants, and gives a four-variable pure integer example.
-/

open scoped BigOperators IntegerVectorNotation Matrix MixedIntegerNotation

@[expose] public section

namespace ReasLib
namespace Optimization
namespace OrderedCover

variable {n : ℕ}

/-- The coordinate embedding sending scalar/vector coordinates `(y, x)` to a mixed point in
`MixedRealPoint 1 n`. -/
def point (y : ℝ) (x : Fin n → ℝ) : MixedRealPoint 1 n :=
  (fun _ ↦ y, x)

/-- The first block of `point y x` is the constant one-coordinate function with value `y`. -/
theorem point_fst
    (y : ℝ) (x : Fin n → ℝ) :
    (point y x).1 = fun _ ↦ y := by
  rfl

/-- The second block of `point y x` is exactly the vector `x`. -/
theorem point_snd
    (y : ℝ) (x : Fin n → ℝ) :
    (point y x).2 = x := by
  rfl

/-- Every `xy : MixedRealPoint 1 n` is reconstructed from its unique first coordinate and its second block. -/
theorem point_eta
    (xy : MixedRealPoint 1 n) :
    point (xy.1 0) xy.2 = xy := by
  -- Extensionality reduces the first block to the unique `Fin 1` coordinate and leaves the
  -- second block unchanged.
  apply Prod.ext
  · funext j
    fin_cases j
    rfl
  · rfl

/-- The ordered-cover optimization program `min h y + ∑ i, c i * x i` with covering
constraints `b i ≤ y + x i` is a mixed integer linear program with one integer
coordinate for `y` and `n` continuous coordinates for `x`. -/
def program
    (h : ℝ) (b c : Fin n → ℝ) :
    MixedIntegerLinearProgram n 1 n :=
  MixedIntegerLinearProgram.ofCoefficients
    (fun _ _ ↦ (-1 : ℝ))
    (fun i j ↦ if j = i then (-1 : ℝ) else 0)
    (fun i ↦ -b i)
    (fun _ ↦ h)
    c

/-- The coefficient data of `program h b c` are exactly the source covering inequalities, right
hand side, and objective coefficients for the covering inequalities and objective. -/
theorem program_def
    (h : ℝ) (b c : Fin n → ℝ) :
    program h b c =
      MixedIntegerLinearProgram.ofCoefficients
        (fun _ _ ↦ (-1 : ℝ))
        (fun i j ↦ if j = i then (-1 : ℝ) else 0)
        (fun i ↦ -b i)
        (fun _ ↦ h)
        c := by
  -- `program` is defined by exactly these coefficient arrays.
  rfl

/-- The LP relaxation of the ordered-cover program allows both `y` and `x`
to vary over `ℝ≥0`. -/
abbrev lpFeasibleSet
    (h : ℝ) (b c : Fin n → ℝ) :
    Set (MixedRealPoint 1 n) :=
  (program h b c).lpRelaxation

/-- The ILP variant of the ordered-cover program requires both the scalar
`y` and the vector `x` to be integral while keeping the same ambient carrier `MixedRealPoint 1 n`.
-/
def ilpFeasibleSet
    (h : ℝ) (b c : Fin n → ℝ) :
    Set (MixedRealPoint 1 n) :=
  lpFeasibleSet h b c ∩ {xy | xy.1 ∈ ℤ^1} ∩ {xy | xy.2 ∈ ℤ^n}

/-- The MILP variant of the ordered-cover program requires the scalar `y` to
be integral and leaves the vector `x` continuous. -/
abbrev milpFeasibleSet
    (h : ℝ) (b c : Fin n → ℝ) :
    Set (MixedRealPoint 1 n) :=
  (program h b c).feasibleSet

/-- The objective function of the ordered-cover program `program h b c`. -/
def objectiveValue
    (h : ℝ) (b c : Fin n → ℝ) :
    MixedRealPoint 1 n → ℝ :=
  (program h b c).objectiveValue

/-- The constant one-coordinate vector with value `y` belongs to
`ℤ^1` exactly when `y` is the real coercion of an integer. -/
theorem constantOne_mem_integerVectors_iff
    (y : ℝ) :
    (fun _ : Fin 1 ↦ y) ∈ ℤ^1 ↔ ∃ z : ℤ, y = (z : ℝ) := by
  constructor
  · intro hyInt
    -- Collapse the one-coordinate integer vector witness to its value at `0`.
    rcases (mem_integerVectors_iff.mp hyInt) with ⟨z, hz⟩
    refine ⟨z 0, ?_⟩
    simpa using congrFun hz 0
  · rintro ⟨z, rfl⟩
    -- Rebuild the constant one-coordinate integer vector from the scalar witness.
    refine (mem_integerVectors_iff).mpr ?_
    refine ⟨fun _ ↦ z, ?_⟩
    funext j
    fin_cases j
    rfl

/-- On coordinates `(y, x)`, the ordered-cover objective is
`h * y + ∑ i, c i * x i`. -/
theorem objectiveValue_point_def
    (h : ℝ) (b c : Fin n → ℝ)
    (y : ℝ) (x : Fin n → ℝ) :
    objectiveValue h b c (point y x) = h * y + ∑ i : Fin n, c i * x i := by
  -- Rewrite the owner objective in source coordinates and simplify the unique integer block.
  rw [objectiveValue, (program h b c).objectiveValue_def]
  simp [program, point, dotProduct, MixedIntegerLinearProgram.ofCoefficients]

/-- Membership of `point y x` in the LP relaxation is exactly the system
`y ≥ 0`, `x ≥ 0`, and `b i ≤ y + x i` for all `i`. -/
theorem point_mem_lpFeasibleSet_iff
    (h : ℝ) (b c : Fin n → ℝ)
    (y : ℝ) (x : Fin n → ℝ) :
    point y x ∈ lpFeasibleSet h b c ↔
      0 ≤ y ∧ 0 ≤ x ∧ ∀ i : Fin n, b i ≤ y + x i := by
  constructor
  · intro hpoint
    -- Convert LP feasibility to the owner inequality system and read off the source variables.
    rcases
      ((program h b c).mem_lpRelaxation_iff (point y x)).mp
        (by simpa [lpFeasibleSet] using hpoint) with
      ⟨hineq, hy_nonneg, hx_nonneg⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [point] using hy_nonneg 0
    · simpa [point] using hx_nonneg
    · intro i
      -- Each owner row inequality is exactly `b i ≤ y + x i` after normalization.
      have hi : -y - x i ≤ -b i := by
        simpa [program, point, Matrix.mulVec, dotProduct,
          MixedIntegerLinearProgram.ofCoefficients] using hineq i
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using neg_le_neg hi
  · rintro ⟨hy_nonneg, hx_nonneg, hcover⟩
    -- Reassemble the owner LP conditions from the source inequalities and nonnegativity data.
    refine ((program h b c).mem_lpRelaxation_iff (point y x)).mpr ?_
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hi : -y - x i ≤ -b i := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using neg_le_neg (hcover i)
      simpa [program, point, Matrix.mulVec, dotProduct,
        MixedIntegerLinearProgram.ofCoefficients] using hi
    · intro j
      fin_cases j
      simpa [point] using hy_nonneg
    · simpa [point] using hx_nonneg

/-- Membership of `point y x` in the ILP variant is exactly the system
`y ∈ ℤ≥0`, `x ∈ ℤ≥0`, and `b i ≤ y + x i` for all `i`. -/
theorem point_mem_ilpFeasibleSet_iff
    (h : ℝ) (b c : Fin n → ℝ)
    (y : ℝ) (x : Fin n → ℝ) :
    point y x ∈ ilpFeasibleSet h b c ↔
      0 ≤ y ∧ 0 ≤ x ∧ (∃ z : ℤ, y = (z : ℝ)) ∧ x ∈ ℤ^n ∧
        ∀ i : Fin n, b i ≤ y + x i := by
  constructor
  · intro hpoint
    -- Unpack ILP feasibility into LP feasibility together with the two integrality blocks.
    rw [ilpFeasibleSet, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_ofPred_eq] at hpoint
    rcases hpoint with ⟨hleft, hx_int⟩
    rcases hleft with ⟨hlp, hy_int⟩
    rcases (point_mem_lpFeasibleSet_iff h b c y x).mp hlp with ⟨hy_nonneg, hx_nonneg, hcover⟩
    rw [point_fst] at hy_int
    refine ⟨hy_nonneg, hx_nonneg, ?_, ?_, hcover⟩
    · exact (constantOne_mem_integerVectors_iff y).mp hy_int
    · simpa [point_snd] using hx_int
  · rintro ⟨hy_nonneg, hx_nonneg, hy_int, hx_int, hcover⟩
    -- Rebuild the three ILP conjuncts from the source data.
    rw [ilpFeasibleSet, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact (point_mem_lpFeasibleSet_iff h b c y x).mpr ⟨hy_nonneg, hx_nonneg, hcover⟩
      · rw [point_fst]
        exact (constantOne_mem_integerVectors_iff y).mpr hy_int
    · simpa [point_snd] using hx_int

/-- Membership of `point y x` in the MILP variant is exactly the system
`y ∈ ℤ≥0`, `x ∈ ℝ≥0`, and `b i ≤ y + x i` for all `i`. -/
theorem point_mem_milpFeasibleSet_iff
    (h : ℝ) (b c : Fin n → ℝ)
    (y : ℝ) (x : Fin n → ℝ) :
    point y x ∈ milpFeasibleSet h b c ↔
      0 ≤ y ∧ 0 ≤ x ∧ (∃ z : ℤ, y = (z : ℝ)) ∧
        ∀ i : Fin n, b i ≤ y + x i := by
  constructor
  · intro hpoint
    -- Read the owner MILP conditions in source coordinates.
    rcases
      ((program h b c).mem_feasibleSet_iff (point y x)).mp
        (by simpa [milpFeasibleSet] using hpoint) with
      ⟨hineq, hy_nonneg, hx_nonneg, hy_int⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [point] using hy_nonneg 0
    · simpa [point] using hx_nonneg
    · simpa [point] using hy_int 0
    · intro i
      -- The matrix row simplifies to the source covering inequality.
      have hi : -y - x i ≤ -b i := by
        simpa [program, point, Matrix.mulVec, dotProduct,
          MixedIntegerLinearProgram.ofCoefficients] using hineq i
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using neg_le_neg hi
  · rintro ⟨hy_nonneg, hx_nonneg, hy_int, hcover⟩
    -- Assemble the owner MILP conditions from the source tuple data.
    refine ((program h b c).mem_feasibleSet_iff (point y x)).mpr ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi : -y - x i ≤ -b i := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using neg_le_neg (hcover i)
      simpa [program, point, Matrix.mulVec, dotProduct,
        MixedIntegerLinearProgram.ofCoefficients] using hi
    · intro j
      fin_cases j
      simpa [point] using hy_nonneg
    · simpa [point] using hx_nonneg
    · intro j
      fin_cases j
      simpa [point] using hy_int

/-- The LP-relaxation objective values attained by the ordered-cover program. -/
abbrev lpObjectiveValues
    (h : ℝ) (b c : Fin n → ℝ) :
    Set ℝ :=
  (program h b c).lpRelaxationObjectiveValues

/-- The ILP objective values attained by the ordered-cover program. -/
def ilpObjectiveValues
    (h : ℝ) (b c : Fin n → ℝ) :
    Set ℝ :=
  objectiveValue h b c '' ilpFeasibleSet h b c

/-- The MILP objective values attained by the ordered-cover program. -/
abbrev milpObjectiveValues
    (h : ℝ) (b c : Fin n → ℝ) :
    Set ℝ :=
  (program h b c).objectiveValues

/-- A real number belongs to `lpObjectiveValues h b c` exactly when it is attained by the source
objective at some LP-feasible point `(y, x)`. -/
theorem mem_lpObjectiveValues_iff
    (h : ℝ) (b c : Fin n → ℝ)
    (r : ℝ) :
    r ∈ lpObjectiveValues h b c ↔
      ∃ y : ℝ, ∃ x : Fin n → ℝ,
        point y x ∈ lpFeasibleSet h b c ∧ objectiveValue h b c (point y x) = r := by
  constructor
  · intro hr
    -- Convert an owner witness into source coordinates using the unique first-block entry.
    rcases
      ((program h b c).mem_lpRelaxationObjectiveValues_iff r).mp
        (by simpa [lpObjectiveValues] using hr) with
      ⟨xy, hxy, hobj⟩
    refine ⟨xy.1 0, xy.2, ?_, ?_⟩
    · simpa [lpFeasibleSet, point_eta] using hxy
    · simpa [objectiveValue, point_eta] using hobj
  · rintro ⟨y, x, hxy, hobj⟩
    -- Use the source witness `point y x` directly in the owner LP-objective image.
    have hr' : r ∈ (program h b c).lpRelaxationObjectiveValues := by
      refine ((program h b c).mem_lpRelaxationObjectiveValues_iff r).mpr ?_
      refine ⟨point y x, ?_, ?_⟩
      · simpa [lpFeasibleSet] using hxy
      · simpa [objectiveValue] using hobj
    simpa [lpObjectiveValues] using hr'

/-- A real number belongs to `ilpObjectiveValues h b c` exactly when it is attained by the source
objective at some ILP-feasible point `(y, x)`. -/
theorem mem_ilpObjectiveValues_iff
    (h : ℝ) (b c : Fin n → ℝ)
    (r : ℝ) :
    r ∈ ilpObjectiveValues h b c ↔
      ∃ y : ℝ, ∃ x : Fin n → ℝ,
        point y x ∈ ilpFeasibleSet h b c ∧ objectiveValue h b c (point y x) = r := by
  rw [ilpObjectiveValues, Set.mem_image]
  constructor
  · rintro ⟨xy, hxy, hobj⟩
    -- Repackage the image witness in source coordinates.
    refine ⟨xy.1 0, xy.2, ?_, ?_⟩
    · simpa [point_eta] using hxy
    · simpa [point_eta] using hobj
  · rintro ⟨y, x, hxy, hobj⟩
    -- The source point is already a valid image witness.
    exact ⟨point y x, hxy, hobj⟩

/-- A real number belongs to `milpObjectiveValues h b c` exactly when it is attained by the
objective at some MILP-feasible point `(y, x)`. -/
theorem mem_milpObjectiveValues_iff
    (h : ℝ) (b c : Fin n → ℝ)
    (r : ℝ) :
    r ∈ milpObjectiveValues h b c ↔
      ∃ y : ℝ, ∃ x : Fin n → ℝ,
        point y x ∈ milpFeasibleSet h b c ∧ objectiveValue h b c (point y x) = r := by
  constructor
  · intro hr
    -- Convert the owner feasible witness to source coordinates via the unique first coordinate.
    rcases
      ((program h b c).mem_objectiveValues_iff r).mp
        (by simpa [milpObjectiveValues] using hr) with
      ⟨xy, hxy, hobj⟩
    refine ⟨xy.1 0, xy.2, ?_, ?_⟩
    · simpa [milpFeasibleSet, point_eta] using hxy
    · simpa [objectiveValue, point_eta] using hobj
  · rintro ⟨y, x, hxy, hobj⟩
    -- Feed the source witness back into the owner attained-value set.
    have hr' : r ∈ (program h b c).objectiveValues := by
      refine ((program h b c).mem_objectiveValues_iff r).mpr ?_
      refine ⟨point y x, ?_, ?_⟩
      · simpa [milpFeasibleSet] using hxy
      · simpa [objectiveValue] using hobj
    simpa [milpObjectiveValues] using hr'

/-- The pure integer program in coordinates `(y, x1, x2, x3)` obtained by negating the
minimization objective with coefficients `(8, 3, 4, 2)` and the three covering inequalities
`y + x1 ≥ 1/5`, `y + x2 ≥ 4/5`, and `y + x3 ≥ 3/2` to give a maximization program
with upper-bound constraints. -/
noncomputable def pilpExample : PureIntegerLinearProgram 3 4 :=
  PureIntegerLinearProgram.ofCoefficients
    ![(-8 : ℝ), -3, -4, -2]
    !![(-1 : ℝ), -1, 0, 0;
      -1, 0, -1, 0;
      -1, 0, 0, -1]
    ![-((1 : ℝ) / 5), -((4 : ℝ) / 5), -((3 : ℝ) / 2)]

/-- The vector in `Fin 4 → ℤ` with entries `y`, `x1`, `x2`, and `x3` in that order. -/
def integerPoint (y x1 x2 x3 : ℤ) : Fin 4 → ℤ :=
  ![y, x1, x2, x3]

/-- For the real cast of an integer point, the three matrix row bounds of `pilpExample`
are equivalent to the covering inequalities with lower bounds `1/5`, `4/5`, and `3/2`. -/
private lemma integerPoint_satisfies_pilpExample_constraints_iff
    (y x1 x2 x3 : ℤ) :
    pilpExample.constraintMatrix *ᵥ (fun i ↦ (integerPoint y x1 x2 x3 i : ℝ)) ≤
        pilpExample.constraintRhs ↔
      (1 / 5 : ℝ) ≤ (y : ℝ) + x1 ∧
        (4 / 5 : ℝ) ≤ (y : ℝ) + x2 ∧
        (3 / 2 : ℝ) ≤ (y : ℝ) + x3 := by
  constructor
  · intro hconstraints
    -- Normalize each of the three owner rows and reverse its negated inequality.
    refine ⟨?_, ?_, ?_⟩
    · have hrow := hconstraints 0
      simp [pilpExample, PureIntegerLinearProgram.ofCoefficients, integerPoint,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hrow
      simpa [add_comm] using hrow
    · have hrow := hconstraints 1
      simp [pilpExample, PureIntegerLinearProgram.ofCoefficients, integerPoint,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hrow
      simpa [add_comm] using hrow
    · have hrow := hconstraints 2
      simp [pilpExample, PureIntegerLinearProgram.ofCoefficients, integerPoint,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hrow
      simpa [add_comm] using hrow
  · rintro ⟨hfirst, hsecond, hthird⟩ i
    -- Enumerate the finite row index and rebuild each canonical negated constraint.
    fin_cases i
    · simpa [pilpExample, PureIntegerLinearProgram.ofCoefficients, integerPoint,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm] using neg_le_neg hfirst
    · simpa [pilpExample, PureIntegerLinearProgram.ofCoefficients, integerPoint,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm] using neg_le_neg hsecond
    · simpa [pilpExample, PureIntegerLinearProgram.ofCoefficients, integerPoint,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm] using neg_le_neg hthird

/-- The real cast of the integer tuple is pointwise nonnegative exactly when all four
integer coordinates are nonnegative. -/
private lemma integerPoint_cast_nonnegative_iff
    (y x1 x2 x3 : ℤ) :
    (0 : Fin 4 → ℝ) ≤ (fun i ↦ (integerPoint y x1 x2 x3 i : ℝ)) ↔
      0 ≤ y ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 := by
  constructor
  · intro hnonnegative
    -- Read the pointwise real inequalities at the four coordinates and remove the casts.
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hy : (0 : ℝ) ≤ (y : ℝ) := by
        simpa [integerPoint] using hnonnegative 0
      exact_mod_cast hy
    · have hx1 : (0 : ℝ) ≤ (x1 : ℝ) := by
        simpa [integerPoint] using hnonnegative 1
      exact_mod_cast hx1
    · have hx2 : (0 : ℝ) ≤ (x2 : ℝ) := by
        simpa [integerPoint] using hnonnegative 2
      exact_mod_cast hx2
    · have hx3 : (0 : ℝ) ≤ (x3 : ℝ) := by
        simpa [integerPoint] using hnonnegative 3
      exact_mod_cast hx3
  · rintro ⟨hy, hx1, hx2, hx3⟩ i
    -- Enumerate the tuple coordinate and transport each integer inequality to `ℝ`.
    fin_cases i
    · have hy' : (0 : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast hy
      simpa [integerPoint] using hy'
    · have hx1' : (0 : ℝ) ≤ (x1 : ℝ) := by
        exact_mod_cast hx1
      simpa [integerPoint] using hx1'
    · have hx2' : (0 : ℝ) ≤ (x2 : ℝ) := by
        exact_mod_cast hx2
      simpa [integerPoint] using hx2'
    · have hx3' : (0 : ℝ) ≤ (x3 : ℝ) := by
        exact_mod_cast hx3
      simpa [integerPoint] using hx3'

/-- Every coordinate of the real cast of the integer tuple has an integer witness. -/
private lemma integerPoint_cast_hasIntegralCoordinates
    (y x1 x2 x3 : ℤ) :
    ∀ j : Fin 4, ∃ z : ℤ, (integerPoint y x1 x2 x3 j : ℝ) = (z : ℝ) := by
  intro j
  -- Use the corresponding integer coordinate itself as the lattice witness.
  exact ⟨integerPoint y x1 x2 x3 j, rfl⟩

/-- The real cast of the integer point `(y, x1, x2, x3)` is feasible for `pilpExample`
exactly when all four coordinates are nonnegative and the sums `y + x1`, `y + x2`, and
`y + x3` are at least `1/5`, `4/5`, and `3/2`, respectively. -/
theorem integerPoint_mem_pilpExample_feasibleSet_iff
    (y x1 x2 x3 : ℤ) :
    (fun i ↦ (integerPoint y x1 x2 x3 i : ℝ)) ∈ pilpExample.feasibleSet ↔
      0 ≤ y ∧
        0 ≤ x1 ∧
        0 ≤ x2 ∧
        0 ≤ x3 ∧
        (1 / 5 : ℝ) ≤ (y : ℝ) + x1 ∧
        (4 / 5 : ℝ) ≤ (y : ℝ) + x2 ∧
        (3 / 2 : ℝ) ≤ (y : ℝ) + x3 := by
  constructor
  · intro hmem
    -- Unpack owner feasibility, then translate its first two components through the interfaces.
    rcases (pilpExample.mem_feasibleSet_iff _).mp hmem with
      ⟨hconstraints, hnonnegative, _⟩
    rcases (integerPoint_cast_nonnegative_iff y x1 x2 x3).mp hnonnegative with
      ⟨hy, hx1, hx2, hx3⟩
    rcases (integerPoint_satisfies_pilpExample_constraints_iff y x1 x2 x3).mp hconstraints with
      ⟨hfirst, hsecond, hthird⟩
    exact ⟨hy, hx1, hx2, hx3, hfirst, hsecond, hthird⟩
  · rintro ⟨hy, hx1, hx2, hx3, hfirst, hsecond, hthird⟩
    -- Reassemble the owner constraints, nonnegativity, and automatic integrality witnesses.
    refine (pilpExample.mem_feasibleSet_iff _).mpr ⟨?_, ?_, ?_⟩
    · exact (integerPoint_satisfies_pilpExample_constraints_iff y x1 x2 x3).mpr
        ⟨hfirst, hsecond, hthird⟩
    · exact (integerPoint_cast_nonnegative_iff y x1 x2 x3).mpr ⟨hy, hx1, hx2, hx3⟩
    · exact integerPoint_cast_hasIntegralCoordinates y x1 x2 x3


end OrderedCover
end Optimization
end ReasLib

end
