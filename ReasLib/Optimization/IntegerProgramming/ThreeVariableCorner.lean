/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CornerPolyhedron
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A corner polyhedron for a three-variable integer program

This module enumerates the integer feasible points of a three-variable system
and defines its Gomory corner polyhedron from an eight-variable tableau. It
shows that five inequalities describe the projection onto the three nonbasic
coordinates by identifying that region with the convex hull of projected
lattice points.

An affine change of variables expresses the original-coordinate inequality
system as the inverse image of the region of nonnegative modular coordinates
whose sum is at least two. This region is the convex hull of the simplices with
positive even coordinate sum.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 6.1 and 6.5.
-/

open scoped BigOperators

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming.ThreeVariableCorner

open ReasLib.Optimization.IntegerProgramming.CornerPolyhedron

/-- The integral feasible set of the three-variable pure integer program, defined by five linear
inequalities and nonnegativity of all three coordinates. -/
def integerFeasibleSet : Set (Fin 3 → ℤ) :=
  {x |
    x 0 + x 1 + x 2 ≤ 2 ∧
    x 2 ≤ 2 * x 0 ∧
    x 2 ≤ 2 * x 1 ∧
    2 * x 0 + x 2 ≤ 2 ∧
    -x 0 + x 1 + x 2 ≤ 1 ∧
    0 ≤ x 0 ∧
    0 ≤ x 1 ∧
    0 ≤ x 2}

/-- Every point of the integer feasible set has third coordinate zero. -/
private lemma thirdCoordinate_eq_zero_of_feasible
    {x : Fin 3 → ℤ} (hx : x ∈ integerFeasibleSet) :
    x 2 = 0 := by
  -- Expand the feasible-set inequalities so `omega` can read the integer constraints directly.
  simp only [integerFeasibleSet, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨hsum, h20, h21, h02, htail, h0, h1, h2⟩
  -- The bounds `x₃ ≤ 2x₁`, `2x₁ + x₃ ≤ 2`, and `0 ≤ x₃` force the third coordinate to vanish.
  omega

/-- The first two coordinates of every integer feasible point belong to `{0, 1}`. -/
private lemma binaryCoordinates_of_feasible
    {x : Fin 3 → ℤ} (hx : x ∈ integerFeasibleSet) :
    (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) := by
  -- First collapse the third coordinate to `0`, then bound the first two coordinates in `[0, 1]`.
  have hx2 : x 2 = 0 := thirdCoordinate_eq_zero_of_feasible hx
  simp only [integerFeasibleSet, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨hsum, h20, h21, h02, htail, h0, h1, h2⟩
  have hx0_bounds : 0 ≤ x 0 ∧ x 0 ≤ 1 := by
    -- The inequality `2 * x₁ + x₃ ≤ 2` becomes `2 * x₁ ≤ 2` after substituting `x₃ = 0`.
    omega
  have hx1_bounds : 0 ≤ x 1 ∧ x 1 ≤ 1 := by
    -- Combining the sum constraint with `-x₁ + x₂ + x₃ ≤ 1` leaves only `x₂ ∈ {0, 1}`.
    omega
  constructor
  · rcases hx0_bounds with ⟨hx0_nonneg, hx0_le⟩
    -- An integer in `[0, 1]` is either `0` or `1`.
    interval_cases hx0 : x 0 <;> simp
  · rcases hx1_bounds with ⟨hx1_nonneg, hx1_le⟩
    -- The same small-interval classification applies to the second coordinate.
    interval_cases hx1 : x 1 <;> simp

/-- With third coordinate zero and the first two coordinates binary, a vector is one of the four
listed points. -/
private lemma eq_listedPoint_of_coordinate_cases
    {x : Fin 3 → ℤ}
    (hx2 : x 2 = 0)
    (hx0 : x 0 = 0 ∨ x 0 = 1)
    (hx1 : x 1 = 0 ∨ x 1 = 1) :
    x = ![0, 0, 0] ∨
      x = ![1, 0, 0] ∨
      x = ![0, 1, 0] ∨
      x = ![1, 1, 0] := by
  -- Enumerate the binary first-coordinate and second-coordinate cases.
  rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1
  · left
    -- Coordinatewise extensionality identifies the function with the listed vector.
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  · right
    right
    left
    -- This is the `(0,1,0)` listed point.
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  · right
    left
    -- This is the `(1,0,0)` listed point.
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  · right
    right
    right
    -- This is the `(1,1,0)` listed point.
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]

/-- Each of the four vectors with binary first two coordinates and third coordinate zero
satisfies the defining inequalities of the integer feasible set. -/
private lemma listedPoint_mem_integerFeasibleSet
    {x : Fin 3 → ℤ}
    (hx :
      x = ![0, 0, 0] ∨
        x = ![1, 0, 0] ∨
        x = ![0, 1, 0] ∨
        x = ![1, 1, 0]) :
    x ∈ integerFeasibleSet := by
  -- Each listed vector satisfies the defining inequalities by direct computation.
  rcases hx with rfl | rfl | rfl | rfl <;> simp [integerFeasibleSet]

/-- The integer feasible set consists of the four vectors with binary first two coordinates and
third coordinate zero. -/
theorem mem_integerFeasibleSet_iff (x : Fin 3 → ℤ) :
    x ∈ integerFeasibleSet ↔
      x = ![0, 0, 0] ∨
      x = ![1, 0, 0] ∨
      x = ![0, 1, 0] ∨
      x = ![1, 1, 0] := by
  constructor
  · intro hx
    -- The feasible-set inequalities first force `x₃ = 0`, then force `x₁, x₂ ∈ {0,1}`.
    have hx2 : x 2 = 0 := thirdCoordinate_eq_zero_of_feasible hx
    have hbinary : (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) :=
      binaryCoordinates_of_feasible hx
    -- Once the coordinates are classified, only the four listed vectors remain.
    exact eq_listedPoint_of_coordinate_cases hx2 hbinary.1 hbinary.2
  · intro hx
    -- The reverse implication is a direct check on the four explicit feasible points.
    exact listedPoint_mem_integerFeasibleSet hx

/-- The rational tableau right-hand side in coordinate order
`(x₁, x₂, x₃, x₅, x₇, x₄, x₆, x₈)`, with the five basic variables first and
nonbasic variables `(x₄, x₆, x₈)` last. -/
def tableauRhs : Fin 5 → ℚ :=
  fun i ↦
    match i.1 with
    | 0 => 1 / 2
    | 1 => 1 / 2
    | 2 => 1
    | _ => 0

/-- The rational tableau matrix in coordinate order `(x₁, x₂, x₃, x₅, x₇, x₄, x₆, x₈)`.
Only the nonbasic columns `(x₄, x₆, x₈)` can have nonzero entries. -/
def tableauMatrix : Matrix (Fin 5) (Fin 8) ℚ :=
  fun i j ↦
    match i.1, j.1 with
    | 0, 5 => 1 / 2
    | 0, 7 => -(1 / 2 : ℚ)
    | 1, 5 => 1 / 6
    | 1, 6 => -(1 / 3 : ℚ)
    | 1, 7 => 1 / 6
    | 2, 5 => 1 / 3
    | 2, 6 => 1 / 3
    | 2, 7 => 1 / 3
    | 3, 5 => 2 / 3
    | 3, 6 => -(1 / 3 : ℚ)
    | 3, 7 => -(4 / 3 : ℚ)
    | 4, 5 => -(4 / 3 : ℚ)
    | 4, 6 => -(1 / 3 : ℚ)
    | 4, 7 => 2 / 3
    | _, _ => 0

/-- The Gomory corner polyhedron for the five-row rational tableau in coordinate order
`(x₁, x₂, x₃, x₅, x₇, x₄, x₆, x₈)`, with the first five coordinates basic. -/
def tableauCorner : Set (Fin 8 → ℝ) :=
  cornerPolyhedron (by decide : 5 ≤ 8) Finset.univ tableauMatrix tableauRhs

/-- The projection from tableau coordinates `(x₁, x₂, x₃, x₅, x₇, x₄, x₆, x₈)` onto the
original variables `(x₁, x₂, x₃)`. -/
def originalProjection : (Fin 8 → ℝ) → Fin 3 → ℝ :=
  fun x ↦ ![x 0, x 1, x 2]

/-- The original-variable projection reads the entries at indices `0`, `1`, and `2`. -/
@[simp] theorem originalProjection_apply (x : Fin 8 → ℝ) :
    originalProjection x = ![x 0, x 1, x 2] := rfl

/-- The projection from tableau coordinates `(x₁, x₂, x₃, x₅, x₇, x₄, x₆, x₈)` onto the
nonbasic variables `(x₄, x₆, x₈)`. -/
def nonbasicProjection : (Fin 8 → ℝ) → Fin 3 → ℝ :=
  fun x ↦ ![x 5, x 6, x 7]

/-- The nonbasic projection reads the entries at indices `5`, `6`, and `7`. -/
@[simp] theorem nonbasicProjection_apply (x : Fin 8 → ℝ) :
    nonbasicProjection x = ![x 5, x 6, x 7] := rfl

/-- The polyhedron in the original variables `(x₁, x₂, x₃)` cut out by
`x₃ ≤ 0`, `x₂ - 1/2 x₃ ≥ 0`, `x₁ + 1/2 x₃ ≤ 1`, and `-x₁ + x₂ + x₃ ≤ 1`. -/
def originalCorner : Set (Fin 3 → ℝ) :=
  {x | x 2 ≤ 0} ∩
    {x | x 2 ≤ 2 * x 1} ∩
      {x | 2 * x 0 + x 2 ≤ 2} ∩
        {x | -x 0 + x 1 + x 2 ≤ 1}

/-- Membership in the original-coordinate corner is equivalent to the four inequalities
`x₃ ≤ 0`, `x₂ - 1/2 x₃ ≥ 0`, `x₁ + 1/2 x₃ ≤ 1`, and `-x₁ + x₂ + x₃ ≤ 1`. -/
theorem mem_originalCorner_iff (x : Fin 3 → ℝ) :
    x ∈ originalCorner ↔
      x 2 ≤ 0 ∧
      x 2 ≤ 2 * x 1 ∧
      2 * x 0 + x 2 ≤ 2 ∧
      -x 0 + x 1 + x 2 ≤ 1 :=
  by
    simp [originalCorner, and_assoc]

/-- The polyhedron in the nonbasic variables `(x₄, x₆, x₈)` for the basis
`(x₁, x₂, x₃, x₅, x₇)`, cut out by the minimal system consisting of the three nonnegativity
inequalities, `x₄ + x₈ ≥ 1`, and `x₄ + x₆ + x₈ ≥ 3`. -/
def nonbasicCorner : Set (Fin 3 → ℝ) :=
  {x |
    0 ≤ x 0 ∧
    0 ≤ x 1 ∧
    0 ≤ x 2 ∧
    1 ≤ x 0 + x 2 ∧
    3 ≤ x 0 + x 1 + x 2}

/-- Membership in the nonbasic corner is equivalent to coordinatewise nonnegativity,
`x₄ + x₈ ≥ 1`, and `x₄ + x₆ + x₈ ≥ 3`. -/
theorem mem_nonbasicCorner_iff (x : Fin 3 → ℝ) :
    x ∈ nonbasicCorner ↔
      0 ≤ x 0 ∧
      0 ≤ x 1 ∧
      0 ≤ x 2 ∧
      1 ≤ x 0 + x 2 ∧
      3 ≤ x 0 + x 1 + x 2 :=
  Iff.rfl

/-- The eight-coordinate tableau point determined by the integral basic variables
`(x₁, x₂, x₃) = (a, b, c)`, in tableau coordinate order. -/
def tableauPoint (a b c : ℤ) : Fin 8 → ℝ :=
  ![
    (a : ℝ),
    (b : ℝ),
    (c : ℝ),
    (2 * a - c : ℤ),
    (2 - 2 * a - c : ℤ),
    (2 - a - b - c : ℤ),
    (2 * b - c : ℤ),
    (1 + a - b - c : ℤ)
  ]

/-- The nonnegative nonbasic triples parametrized by the first three integral basic coordinates
`(a, b, c)` through the tableau equations. -/
def projectedLattice : Set (Fin 3 → ℝ) :=
  {y |
    0 ≤ y 0 ∧
    0 ≤ y 1 ∧
    0 ≤ y 2 ∧
    ∃ a b c : ℤ,
      y = ![
        ((2 - a - b - c : ℤ) : ℝ),
        ((2 * b - c : ℤ) : ℝ),
        ((1 + a - b - c : ℤ) : ℝ)
      ]}

/-- If the three nonbasic expressions determined by an integer triple `(a, b, c)` are
nonnegative, their real casts form a point of the projected lattice. -/
lemma mem_projectedLattice_of_witness
    {a b c : ℤ}
    (hy0 : 0 ≤ (2 - a - b - c : ℤ))
    (hy1 : 0 ≤ (2 * b - c : ℤ))
    (hy2 : 0 ≤ (1 + a - b - c : ℤ)) :
    ![
      ((2 - a - b - c : ℤ) : ℝ),
      ((2 * b - c : ℤ) : ℝ),
      ((1 + a - b - c : ℤ) : ℝ)
    ] ∈ projectedLattice := by
  -- The three displayed coordinates are nonnegative and are witnessed by the same integer triple.
  refine ⟨?_, ?_, ?_, a, b, c, rfl⟩
  · simpa using (show (0 : ℝ) ≤ ((2 - a - b - c : ℤ) : ℝ) from by exact_mod_cast hy0)
  · simpa using (show (0 : ℝ) ≤ ((2 * b - c : ℤ) : ℝ) from by exact_mod_cast hy1)
  · simpa using (show (0 : ℝ) ≤ ((1 + a - b - c : ℤ) : ℝ) from by exact_mod_cast hy2)

/-- For each integer triple `(a, b, c)`, the nonbasic projection of its tableau point is
the triple at tableau indices `5`, `6`, and `7` in that order. -/
lemma nonbasicProjection_tableauPoint (a b c : ℤ) :
    nonbasicProjection (tableauPoint a b c) =
      ![
        ((2 - a - b - c : ℤ) : ℝ),
        ((2 * b - c : ℤ) : ℝ),
        ((1 + a - b - c : ℤ) : ℝ)
      ] := by
  -- The nonbasic projection just reads off coordinates `5`, `6`, and `7`.
  ext i
  fin_cases i <;> simp [tableauPoint, nonbasicProjection]

/-- The explicit tableau point of an integer triple `(a, b, c)` lies in the Gomory corner
relaxation for the full five-variable basis if its three nonbasic coordinates are nonnegative. -/
lemma tableauPoint_mem_gomoryCornerRelaxation
    {a b c : ℤ}
    (hy0 : 0 ≤ (2 - a - b - c : ℤ))
    (hy1 : 0 ≤ (2 * b - c : ℤ))
    (hy2 : 0 ≤ (1 + a - b - c : ℤ)) :
    tableauPoint a b c ∈
      gomoryCornerRelaxation (by decide : 5 ≤ 8) Finset.univ
        tableauMatrix tableauRhs := by
  -- Expand the relaxation membership into the tableau equations, integrality, and nonbasic
  -- nonnegativity obligations.
  have hN :
      cornerNonbasicIndices (by decide : 5 ≤ 8) Finset.univ =
        ({5, 6, 7} : Finset (Fin 8)) := by
    ext j
    rw [memCornerNonbasicIndicesIff]
    fin_cases j <;> decide
  rw [memGomoryCornerRelaxationIff]
  refine ⟨?_, ?_, ?_⟩
  · -- Each tableau row is a direct computation in the explicit rational tableau matrix.
    intro i hi
    rw [hN]
    fin_cases i <;>
      simp [tableauPoint, tableauMatrix, tableauRhs] <;>
      linarith
  · -- The first five coordinates are integer by construction.
    rw [memMixedIntegerPrefixLatticeIff]
    intro i
    fin_cases i
    · exact ⟨a, by simp [tableauPoint]⟩
    · exact ⟨b, by simp [tableauPoint]⟩
    · exact ⟨c, by simp [tableauPoint]⟩
    · exact ⟨2 * a - c, by simp [tableauPoint]⟩
    · exact ⟨2 - 2 * a - c, by simp [tableauPoint]⟩
  · -- Only coordinates `5`, `6`, and `7` are constrained to be nonnegative.
    intro j hj
    rw [hN] at hj
    fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simp at hj
    · simpa [tableauPoint] using
        (show (0 : ℝ) ≤ ((2 - a - b - c : ℤ) : ℝ) from by exact_mod_cast hy0)
    · simpa [tableauPoint] using
        (show (0 : ℝ) ≤ ((2 * b - c : ℤ) : ℝ) from by exact_mod_cast hy1)
    · simpa [tableauPoint] using
        (show (0 : ℝ) ≤ ((1 + a - b - c : ℤ) : ℝ) from by exact_mod_cast hy2)

/-- The nonbasic image of the Gomory corner relaxation for the full five-variable basis
is exactly the projected lattice determined by the integral basic coordinates. -/
lemma nonbasicImage_gomoryRelaxation_eq_projectedLattice :
    nonbasicProjection ''
        gomoryCornerRelaxation (by decide : 5 ≤ 8) Finset.univ tableauMatrix
          tableauRhs =
      projectedLattice := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [memGomoryCornerRelaxationIff] at hx
    rcases hx with ⟨hx_eq, hx_int, hx_nonneg⟩
    rw [memMixedIntegerPrefixLatticeIff] at hx_int
    have hN :
        cornerNonbasicIndices (by decide : 5 ≤ 8) Finset.univ =
          ({5, 6, 7} : Finset (Fin 8)) := by
      ext j
      rw [memCornerNonbasicIndicesIff]
      fin_cases j <;> decide
    rcases hx_int 0 with ⟨a, ha⟩
    rcases hx_int 1 with ⟨b, hb⟩
    rcases hx_int 2 with ⟨c, hc⟩
    have ha0 : x 0 = (a : ℝ) := by
      simpa using ha
    have hb1 : x 1 = (b : ℝ) := by
      simpa using hb
    have hc2 : x 2 = (c : ℝ) := by
      simpa using hc
    have hy0 : 0 ≤ x 5 := hx_nonneg 5 (by rw [hN]; decide)
    have hy1 : 0 ≤ x 6 := hx_nonneg 6 (by rw [hN]; decide)
    have hy2 : 0 ≤ x 7 := hx_nonneg 7 (by rw [hN]; decide)
    have hrow0 :
        x 0 = (1 / 2 : ℝ) - ((1 / 2 : ℝ) * x 5 + -((1 / 2 : ℝ) * x 7)) := by
      simpa [hN, tableauMatrix, tableauRhs] using hx_eq 0 (by simp)
    have hrow0' :
        x 0 = (1 / 2 : ℝ) - (1 / 2 : ℝ) * x 5 + (1 / 2 : ℝ) * x 7 := by
      linarith
    have hrow1 :
        x 1 =
          (1 / 2 : ℝ) -
            ((1 / 6 : ℝ) * x 5 + (-((1 / 3 : ℝ) * x 6) + (1 / 6 : ℝ) * x 7)) := by
      simpa [hN, tableauMatrix, tableauRhs] using hx_eq 1 (by simp)
    have hrow1' :
        x 1 =
          (1 / 2 : ℝ) - (1 / 6 : ℝ) * x 5 + (1 / 3 : ℝ) * x 6 - (1 / 6 : ℝ) * x 7 := by
      linarith
    have hrow2 :
        x 2 =
          (1 : ℝ) - ((1 / 3 : ℝ) * x 5 + ((1 / 3 : ℝ) * x 6 + (1 / 3 : ℝ) * x 7)) := by
      simpa [hN, tableauMatrix, tableauRhs] using hx_eq 2 (by simp)
    have hrow2' :
        x 2 =
          (1 : ℝ) - (1 / 3 : ℝ) * x 5 - (1 / 3 : ℝ) * x 6 - (1 / 3 : ℝ) * x 7 := by
      linarith
    have hrow0z : x 7 = 2 * (a : ℝ) + x 5 - 1 := by
      nlinarith [ha0, hrow0']
    have hrow1z : 6 * (b : ℝ) = 3 - x 5 + 2 * x 6 - x 7 := by
      nlinarith [hb1, hrow1']
    have hrow2z : x 6 = 3 - 3 * (c : ℝ) - x 5 - x 7 := by
      nlinarith [hc2, hrow2']
    have hx5R : x 5 = 2 - (a : ℝ) - (b : ℝ) - (c : ℝ) := by
      linarith [hrow0z, hrow1z, hrow2z]
    have hx7R : x 7 = 1 + (a : ℝ) - (b : ℝ) - (c : ℝ) := by
      linarith [hrow0z, hx5R]
    have hx6R : x 6 = 2 * (b : ℝ) - (c : ℝ) := by
      linarith [hrow2z, hx5R, hx7R]
    have hx5 : x 5 = ((2 - a - b - c : ℤ) : ℝ) := by
      calc
        x 5 = 2 - (a : ℝ) - (b : ℝ) - (c : ℝ) := hx5R
        _ = ((2 - a - b - c : ℤ) : ℝ) := by
              norm_num
    have hx6 : x 6 = ((2 * b - c : ℤ) : ℝ) := by
      calc
        x 6 = 2 * (b : ℝ) - (c : ℝ) := hx6R
        _ = ((2 * b - c : ℤ) : ℝ) := by
              norm_num
    have hx7 : x 7 = ((1 + a - b - c : ℤ) : ℝ) := by
      calc
        x 7 = 1 + (a : ℝ) - (b : ℝ) - (c : ℝ) := hx7R
        _ = ((1 + a - b - c : ℤ) : ℝ) := by
              norm_num
    refine ⟨?_, ?_, ?_, a, b, c, ?_⟩
    · simpa [nonbasicProjection] using hy0
    · simpa [nonbasicProjection] using hy1
    · simpa [nonbasicProjection] using hy2
    · ext i
      fin_cases i <;> simp [nonbasicProjection, hx5, hx6, hx7]
  · intro hy
    rcases hy with ⟨hy0, hy1, hy2, a, b, c, rfl⟩
    have hy0R : (0 : ℝ) ≤ ((2 - a - b - c : ℤ) : ℝ) := by
      simpa using hy0
    have hy1R : (0 : ℝ) ≤ ((2 * b - c : ℤ) : ℝ) := by
      simpa using hy1
    have hy2R : (0 : ℝ) ≤ ((1 + a - b - c : ℤ) : ℝ) := by
      simpa using hy2
    have hy0Z : 0 ≤ (2 - a - b - c : ℤ) := by
      exact_mod_cast hy0R
    have hy1Z : 0 ≤ (2 * b - c : ℤ) := by
      exact_mod_cast hy1R
    have hy2Z : 0 ≤ (1 + a - b - c : ℤ) := by
      exact_mod_cast hy2R
    refine ⟨tableauPoint a b c, ?_, ?_⟩
    · exact tableauPoint_mem_gomoryCornerRelaxation hy0Z hy1Z hy2Z
    · exact nonbasicProjection_tableauPoint a b c

/-- The nonbasic image of the tableau corner polyhedron is the real convex hull of the projected
lattice, since the coordinate projection commutes with taking the convex hull. -/
lemma nonbasicImage_eq_convexHull_projectedLattice :
    nonbasicProjection '' tableauCorner =
      convexHull ℝ projectedLattice := by
  -- Repackage the coordinate projection as a linear map so the image passes through `convexHull`.
  let proj : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := nonbasicProjection
      map_add' := by
        intro x z
        ext i
        fin_cases i <;> simp [nonbasicProjection]
      map_smul' := by
        intro t x
        ext i
        fin_cases i <;> simp [nonbasicProjection] }
  calc
    nonbasicProjection '' tableauCorner
        = proj '' convexHull ℝ
            (gomoryCornerRelaxation (by decide : 5 ≤ 8) Finset.univ tableauMatrix
              tableauRhs) := by
              simp [tableauCorner, proj, cornerPolyhedronEqConvexHull]
    _ = convexHull ℝ
          (proj ''
            gomoryCornerRelaxation (by decide : 5 ≤ 8) Finset.univ tableauMatrix
              tableauRhs) := by
              simpa using
                (LinearMap.image_convexHull proj
                  (gomoryCornerRelaxation (by decide : 5 ≤ 8) Finset.univ tableauMatrix
                    tableauRhs))
    _ = convexHull ℝ projectedLattice := by
          have himage :
              proj ''
                  gomoryCornerRelaxation (by decide : 5 ≤ 8) Finset.univ tableauMatrix
                    tableauRhs =
                projectedLattice := by
            simpa [proj] using nonbasicImage_gomoryRelaxation_eq_projectedLattice
          rw [himage]

/-- Every projected lattice point satisfies the five defining inequalities of the nonbasic corner. -/
private lemma projectedLattice_subset_nonbasicCorner :
    projectedLattice ⊆ nonbasicCorner := by
  intro y hy
  rcases hy with ⟨hy0, hy1, hy2, a, b, c, rfl⟩
  have hy0R : (0 : ℝ) ≤ ((2 - a - b - c : ℤ) : ℝ) := by
    simpa using hy0
  have hy1R : (0 : ℝ) ≤ ((2 * b - c : ℤ) : ℝ) := by
    simpa using hy1
  have hy2R : (0 : ℝ) ≤ ((1 + a - b - c : ℤ) : ℝ) := by
    simpa using hy2
  have hy0Z : 0 ≤ (2 - a - b - c : ℤ) := by
    exact_mod_cast hy0R
  have hy1Z : 0 ≤ (2 * b - c : ℤ) := by
    exact_mod_cast hy1R
  have hy2Z : 0 ≤ (1 + a - b - c : ℤ) := by
    exact_mod_cast hy2R
  have hsumZ : 3 ≤ (3 - 3 * c : ℤ) := by
    omega
  have hbridgeZ : 1 ≤ (3 - 2 * b - 2 * c : ℤ) := by
    omega
  -- The displayed inequalities reduce to linear arithmetic on the integer parameters.
  refine ⟨hy0, hy1, hy2, ?_, ?_⟩
  · have hpairR :
        1 ≤ (((2 - a - b - c : ℤ) : ℝ) + ((1 + a - b - c : ℤ) : ℝ)) := by
      rw [show
        (((2 - a - b - c : ℤ) : ℝ) + ((1 + a - b - c : ℤ) : ℝ)) =
          ((3 - 2 * b - 2 * c : ℤ) : ℝ) by
            norm_num
            ring]
      exact_mod_cast hbridgeZ
    simpa using hpairR
  · have hsumR :
        3 ≤
          (((2 - a - b - c : ℤ) : ℝ) + ((2 * b - c : ℤ) : ℝ) +
            ((1 + a - b - c : ℤ) : ℝ)) := by
      rw [show
        (((2 - a - b - c : ℤ) : ℝ) + ((2 * b - c : ℤ) : ℝ) +
            ((1 + a - b - c : ℤ) : ℝ)) =
          ((3 - 3 * c : ℤ) : ℝ) by
            norm_num
            ring]
      exact_mod_cast hsumZ
    simpa [add_assoc] using hsumR

/-- For positive `n`, the two vertices with middle coordinate `3n - 1` on the slice of
total coordinate sum `3n` belong to the projected lattice. -/
private lemma threeSliceUpperVertices_mem_projectedLattice
    {n : ℕ} (hn : 0 < n) :
    ![1, (3 * n : ℝ) - 1, 0] ∈ projectedLattice ∧
      ![0, (3 * n : ℝ) - 1, 1] ∈ projectedLattice := by
  constructor
  · -- The witness `(a,b,c) = (0,n,1-n)` produces the left upper vertex.
    have hmem :=
      mem_projectedLattice_of_witness
        (a := 0) (b := (n : ℤ)) (c := (1 - n : ℤ))
        (by omega) (by omega) (by omega)
    have hvec :
        ![1, (3 * n : ℝ) - 1, 0] =
          ![
            ((2 - (0 : ℤ) - (n : ℤ) - (1 - n : ℤ) : ℤ) : ℝ),
            ((2 * (n : ℤ) - (1 - n : ℤ) : ℤ) : ℝ),
            ((1 + (0 : ℤ) - (n : ℤ) - (1 - n : ℤ) : ℤ) : ℝ)
          ] := by
      ext i
      fin_cases i
      · norm_num
      · simp
        ring_nf
      · norm_num
    rw [hvec]
    exact hmem
  · -- The witness `(a,b,c) = (1,n,1-n)` produces the right upper vertex.
    have hmem :=
      mem_projectedLattice_of_witness
        (a := 1) (b := (n : ℤ)) (c := (1 - n : ℤ))
        (by omega) (by omega) (by omega)
    have hvec :
        ![0, (3 * n : ℝ) - 1, 1] =
          ![
            ((2 - (1 : ℤ) - (n : ℤ) - (1 - n : ℤ) : ℤ) : ℝ),
            ((2 * (n : ℤ) - (1 - n : ℤ) : ℤ) : ℝ),
            ((1 + (1 : ℤ) - (n : ℤ) - (1 - n : ℤ) : ℤ) : ℝ)
          ] := by
      ext i
      fin_cases i
      · norm_num
      · simp
        ring_nf
      · norm_num
    rw [hvec]
    exact hmem

/-- The first- and third-axis vertices on the slices of sum `6m + 3` belong to the projected lattice. -/
private lemma threeSliceOddAxisVertices_mem_projectedLattice
    (m : ℕ) :
    ![(6 * m + 3 : ℝ), 0, 0] ∈ projectedLattice ∧
      ![0, 0, (6 * m + 3 : ℝ)] ∈ projectedLattice := by
  constructor
  · -- The witness `(-3m-1,-m,-2m)` lands on the first axis vertex.
    have hmem :=
      mem_projectedLattice_of_witness
        (a := (-((3 * m : ℤ)) - 1 : ℤ)) (b := (-(m : ℤ))) (c := (-(2 * m : ℤ)))
        (by omega) (by omega) (by omega)
    have hvec :
        ![(6 * m + 3 : ℝ), 0, 0] =
          ![
            ((2 - (-((3 * m : ℤ)) - 1 : ℤ) - (-(m : ℤ)) - (-(2 * m : ℤ)) : ℤ) : ℝ),
            ((2 * (-(m : ℤ)) - (-(2 * m : ℤ)) : ℤ) : ℝ),
            ((1 + (-((3 * m : ℤ)) - 1 : ℤ) - (-(m : ℤ)) - (-(2 * m : ℤ)) : ℤ) : ℝ)
          ] := by
      ext i
      fin_cases i <;> norm_num <;> ring
    rw [hvec]
    exact hmem
  · -- The witness `(3m+2,-m,-2m)` lands on the third-coordinate axis vertex.
    have hmem :=
      mem_projectedLattice_of_witness
        (a := ((3 * m : ℤ) + 2 : ℤ)) (b := (-(m : ℤ))) (c := (-(2 * m : ℤ)))
        (by omega) (by omega) (by omega)
    have hvec :
        ![0, 0, (6 * m + 3 : ℝ)] =
          ![
            ((2 - ((3 * m : ℤ) + 2 : ℤ) - (-(m : ℤ)) - (-(2 * m : ℤ)) : ℤ) : ℝ),
            ((2 * (-(m : ℤ)) - (-(2 * m : ℤ)) : ℤ) : ℝ),
            ((1 + ((3 * m : ℤ) + 2 : ℤ) - (-(m : ℤ)) - (-(2 * m : ℤ)) : ℤ) : ℝ)
          ] := by
      ext i
      fin_cases i <;> norm_num <;> ring
    rw [hvec]
    exact hmem

/-- For positive `m`, the first- and third-axis vertices at sum `6m` belong to the projected lattice
hull as midpoints of the corresponding vertices at sums `6m - 3` and `6m + 3`. -/
private lemma evenAxisVertices_mem_convexHull_projectedLattice
    {m : ℕ} (hm : 0 < m) :
    ![(6 * m : ℝ), 0, 0] ∈ convexHull ℝ projectedLattice ∧
      ![0, 0, (6 * m : ℝ)] ∈ convexHull ℝ projectedLattice := by
  rcases threeSliceOddAxisVertices_mem_projectedLattice (m - 1) with
    ⟨hlowAxis, hlowLifted⟩
  rcases threeSliceOddAxisVertices_mem_projectedLattice m with
    ⟨hhighAxis, hhighLifted⟩
  have hcombine :
      ∀ {u v : Fin 3 → ℝ},
        u ∈ convexHull ℝ projectedLattice →
        v ∈ convexHull ℝ projectedLattice →
        (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ convexHull ℝ projectedLattice := by
    intro u v hu hv
    -- Convexity of the hull closes any midpoint combination of two hull points.
    exact
      (convex_iff_add_mem.mp (convex_convexHull ℝ projectedLattice))
        hu hv (by norm_num) (by norm_num) (by norm_num)
  constructor
  · -- The first axis vertex is the midpoint of the adjacent odd first-axis vertices.
    have hmid :
        (1 / 2 : ℝ) • ![6 * ((m - 1 : ℕ) : ℝ) + 3, 0, 0] +
            (1 / 2 : ℝ) • ![(6 * m + 3 : ℝ), 0, 0] ∈
          convexHull ℝ projectedLattice := by
      exact
        hcombine
          (subset_convexHull ℝ projectedLattice hlowAxis)
          (subset_convexHull ℝ projectedLattice hhighAxis)
    have hrepr :
        ![(6 * m : ℝ), 0, 0] =
          (1 / 2 : ℝ) • ![6 * ((m - 1 : ℕ) : ℝ) + 3, 0, 0] +
            (1 / 2 : ℝ) • ![(6 * m + 3 : ℝ), 0, 0] := by
      ext i
      fin_cases i <;> simp
      have hm_pred_nat : m - 1 + 1 = m := Nat.succ_pred_eq_of_pos hm
      have hm_pred : (((m - 1 : ℕ) : ℝ) + 1) = m := by
        exact_mod_cast hm_pred_nat
      nlinarith [hm_pred]
    rw [hrepr]
    exact hmid
  · -- The third-axis vertex is the midpoint of the adjacent odd third-axis vertices.
    have hmid :
        (1 / 2 : ℝ) • ![0, 0, 6 * ((m - 1 : ℕ) : ℝ) + 3] +
            (1 / 2 : ℝ) • ![0, 0, (6 * m + 3 : ℝ)] ∈
          convexHull ℝ projectedLattice := by
      exact
        hcombine
          (subset_convexHull ℝ projectedLattice hlowLifted)
          (subset_convexHull ℝ projectedLattice hhighLifted)
    have hrepr :
        ![0, 0, (6 * m : ℝ)] =
          (1 / 2 : ℝ) • ![0, 0, 6 * ((m - 1 : ℕ) : ℝ) + 3] +
            (1 / 2 : ℝ) • ![0, 0, (6 * m + 3 : ℝ)] := by
      ext i
      fin_cases i <;> simp
      have hm_pred_nat : m - 1 + 1 = m := Nat.succ_pred_eq_of_pos hm
      have hm_pred : (((m - 1 : ℕ) : ℝ) + 1) = m := by
        exact_mod_cast hm_pred_nat
      nlinarith [hm_pred]
    rw [hrepr]
    exact hmid

/-- For positive `n`, the first- and third-axis vertices at sum `3n` belong to the projected
lattice hull, directly at odd levels and by midpoint interpolation at even levels. -/
private lemma threeSliceAxisVertices_mem_convexHull_projectedLattice
    {n : ℕ} (hn : 0 < n) :
    ![(3 * n : ℝ), 0, 0] ∈ convexHull ℝ projectedLattice ∧
      ![0, 0, (3 * n : ℝ)] ∈ convexHull ℝ projectedLattice := by
  rcases Nat.even_or_odd n with hEven | hOdd
  · rcases hEven with ⟨m, rfl⟩
    have hm : 0 < m := by omega
    rcases evenAxisVertices_mem_convexHull_projectedLattice hm with
      ⟨haxis, hlifted⟩
    constructor
    · -- The even `3n` case is exactly the midpoint bridge established above.
      convert haxis using 1
      ext i
      fin_cases i
      · simp
        ring_nf
      · simp
      · simp
    · -- The same midpoint bridge handles the third-axis vertex.
      convert hlifted using 1
      ext i
      fin_cases i
      · simp
      · simp
      · simp
        ring_nf
  · rcases hOdd with ⟨m, rfl⟩
    rcases threeSliceOddAxisVertices_mem_projectedLattice m with
      ⟨haxis, hlifted⟩
    constructor
    · -- Odd `3n` levels are already lattice points, hence belong to the hull.
      have haxis' :
          ![3 * ((2 * m + 1 : ℕ) : ℝ), 0, 0] ∈ convexHull ℝ projectedLattice := by
        convert (subset_convexHull ℝ projectedLattice haxis) using 1
        ext i
        fin_cases i
        · simp
          ring_nf
        · simp
        · simp
      exact haxis'
    · -- The third-axis odd case is identical.
      have hlifted' :
          ![0, 0, 3 * ((2 * m + 1 : ℕ) : ℝ)] ∈ convexHull ℝ projectedLattice := by
        have hvec :
            ![0, 0, 3 * ((2 * m + 1 : ℕ) : ℝ)] = ![0, 0, (6 * m + 3 : ℝ)] := by
          ext i
          fin_cases i
          · simp
          · simp
          · simp
            ring_nf
        rw [hvec]
        exact subset_convexHull ℝ projectedLattice hlifted
      exact hlifted'

/-- If `n` is positive and `σ` lies between `3n` and `3(n + 1)`, the four vertices of
the slice of sum `σ` belong to the projected lattice hull by interpolation. -/
private lemma sliceVertices_mem_convexHull_of_adjacentThreeLevels
    {σ : ℝ} {n : ℕ}
    (hn : 0 < n)
    (hleft : (3 * n : ℝ) ≤ σ)
    (hright : σ ≤ (3 * (n + 1) : ℝ)) :
    ![σ, 0, 0] ∈ convexHull ℝ projectedLattice ∧
      ![1, σ - 1, 0] ∈ convexHull ℝ projectedLattice ∧
      ![0, σ - 1, 1] ∈ convexHull ℝ projectedLattice ∧
      ![0, 0, σ] ∈ convexHull ℝ projectedLattice := by
  let a : ℝ := ((3 * (n + 1) : ℝ) - σ) / 3
  let b : ℝ := (σ - (3 * n : ℝ)) / 3
  have ha_nonneg : 0 ≤ a := by
    -- The upper bound on the slice sum makes the lower-level coefficient nonnegative.
    dsimp [a]
    nlinarith
  have hb_nonneg : 0 ≤ b := by
    -- The lower bound on the slice sum makes the upper-level coefficient nonnegative.
    dsimp [b]
    nlinarith
  have hab : a + b = 1 := by
    -- The two strip coefficients form a convex pair.
    dsimp [a, b]
    ring
  have hcombine :
      ∀ {u v : Fin 3 → ℝ},
        u ∈ convexHull ℝ projectedLattice →
        v ∈ convexHull ℝ projectedLattice →
        a • u + b • v ∈ convexHull ℝ projectedLattice := by
    intro u v hu hv
    -- All four slice vertices are obtained from one adjacent-level convex combination pattern.
    exact
      (convex_iff_add_mem.mp (convex_convexHull ℝ projectedLattice))
        hu hv ha_nonneg hb_nonneg hab
  rcases threeSliceAxisVertices_mem_convexHull_projectedLattice hn with
    ⟨haxisLower, hliftedLower⟩
  rcases
      threeSliceAxisVertices_mem_convexHull_projectedLattice (Nat.succ_pos n) with
    ⟨haxisUpper, hliftedUpper⟩
  rcases threeSliceUpperVertices_mem_projectedLattice hn with
    ⟨hupperLower, hupperLiftedLower⟩
  rcases
      threeSliceUpperVertices_mem_projectedLattice (Nat.succ_pos n) with
    ⟨hupperUpper, hupperLiftedUpper⟩
  have haxisUpper' :
      ![(3 * (n + 1) : ℝ), 0, 0] ∈ convexHull ℝ projectedLattice := by
    simpa using haxisUpper
  have hliftedUpper' :
      ![0, 0, (3 * (n + 1) : ℝ)] ∈ convexHull ℝ projectedLattice := by
    simpa using hliftedUpper
  have hupperUpper' :
      ![1, (3 * (n + 1) : ℝ) - 1, 0] ∈ projectedLattice := by
    simpa using hupperUpper
  have hupperLiftedUpper' :
      ![0, (3 * (n + 1) : ℝ) - 1, 1] ∈ projectedLattice := by
    simpa using hupperLiftedUpper
  have hσAxis :
      ![σ, 0, 0] ∈ convexHull ℝ projectedLattice := by
    -- Interpolate the first-axis endpoints directly in `Fin 3 → ℝ`.
    have hcomboAxis :
        a • ![(3 * n : ℝ), 0, 0] + b • ![(3 * (n + 1) : ℝ), 0, 0] ∈
          convexHull ℝ projectedLattice := by
      exact hcombine haxisLower haxisUpper'
    have hrepr :
        ![σ, 0, 0] =
          a • ![(3 * n : ℝ), 0, 0] + b • ![(3 * (n + 1) : ℝ), 0, 0] := by
      ext i
      fin_cases i <;> dsimp [a, b] <;> ring
    simpa [hrepr] using hcomboAxis
  have hσUpper :
      ![1, σ - 1, 0] ∈ convexHull ℝ projectedLattice := by
    -- The upper-left vertex uses the same coefficients on the adjacent `3n` upper vertices.
    have hcomboUpper :
        a • ![1, (3 * n : ℝ) - 1, 0] + b • ![1, (3 * (n + 1) : ℝ) - 1, 0] ∈
          convexHull ℝ projectedLattice := by
      exact
        hcombine
          (subset_convexHull ℝ projectedLattice hupperLower)
          (subset_convexHull ℝ projectedLattice hupperUpper')
    have hrepr :
        ![1, σ - 1, 0] =
          a • ![1, (3 * n : ℝ) - 1, 0] + b • ![1, (3 * (n + 1) : ℝ) - 1, 0] := by
      ext i
      fin_cases i <;> dsimp [a, b] <;> ring
    simpa [hrepr] using hcomboUpper
  have hσLifted :
      ![0, σ - 1, 1] ∈ convexHull ℝ projectedLattice := by
    -- The upper-right vertex is treated identically on the other non-axis family.
    have hcomboLifted :
        a • ![0, (3 * n : ℝ) - 1, 1] + b • ![0, (3 * (n + 1) : ℝ) - 1, 1] ∈
          convexHull ℝ projectedLattice := by
      exact
        hcombine
          (subset_convexHull ℝ projectedLattice hupperLiftedLower)
          (subset_convexHull ℝ projectedLattice hupperLiftedUpper')
    have hrepr :
        ![0, σ - 1, 1] =
          a • ![0, (3 * n : ℝ) - 1, 1] + b • ![0, (3 * (n + 1) : ℝ) - 1, 1] := by
      ext i
      fin_cases i <;> dsimp [a, b] <;> ring
    simpa [hrepr] using hcomboLifted
  have hσAxisLifted :
      ![0, 0, σ] ∈ convexHull ℝ projectedLattice := by
    -- The third-axis endpoints interpolate exactly as the first-axis ones did.
    have hcomboAxisLifted :
        a • ![0, 0, (3 * n : ℝ)] + b • ![0, 0, (3 * (n + 1) : ℝ)] ∈
          convexHull ℝ projectedLattice := by
      exact hcombine hliftedLower hliftedUpper'
    have hrepr :
        ![0, 0, σ] =
          a • ![0, 0, (3 * n : ℝ)] + b • ![0, 0, (3 * (n + 1) : ℝ)] := by
      ext i
      fin_cases i <;> dsimp [a, b] <;> ring
    simpa [hrepr] using hcomboAxisLifted
  exact ⟨hσAxis, hσUpper, hσLifted, hσAxisLifted⟩

/-- A point of the nonbasic corner with coordinate sum `σ` lies in the convex hull of the
four vertices of the corresponding slice quadrilateral. -/
private lemma mem_convexHull_sliceVertices
    {σ : ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ nonbasicCorner)
    (hσ : y 0 + y 1 + y 2 = σ) :
    y ∈ convexHull ℝ
      ({![σ, 0, 0], ![1, σ - 1, 0], ![0, σ - 1, 1], ![0, 0, σ]} : Set (Fin 3 → ℝ)) := by
  rw [mem_nonbasicCorner_iff] at hy
  rcases hy with ⟨hy0, hy1, hy2, hy02, hySum⟩
  have hσ_sub_one_pos : 0 < σ - 1 := by
    linarith
  have hy1_le : y 1 ≤ σ - 1 := by
    linarith [hy02, hσ]
  have hσ_sub_y1_pos : 0 < σ - y 1 := by
    linarith [hy02, hσ]
  have hy02sum : y 0 + y 2 = σ - y 1 := by
    linarith
  let lam : ℝ := y 1 / (σ - 1)
  let mu : ℝ := y 2 / (σ - y 1)
  have hlam_nonneg : 0 ≤ lam := by
    dsimp [lam]
    exact div_nonneg hy1 hσ_sub_one_pos.le
  have hmu_nonneg : 0 ≤ mu := by
    dsimp [mu]
    exact div_nonneg hy2 hσ_sub_y1_pos.le
  have hlam_eq : lam * (σ - 1) = y 1 := by
    dsimp [lam]
    field_simp [hσ_sub_one_pos.ne']
  have hmu_eq : mu * (σ - y 1) = y 2 := by
    dsimp [mu]
    field_simp [hσ_sub_y1_pos.ne']
  have hlam_le : lam ≤ 1 := by
    nlinarith [hlam_eq, hy1_le]
  have hmu_le : mu ≤ 1 := by
    have hy2_le : y 2 ≤ σ - y 1 := by
      linarith [hy0, hσ]
    nlinarith [hmu_eq, hy2_le]
  have hbalance : (1 - lam) * σ + lam = σ - y 1 := by
    linarith
  have hmu_comp : (1 - mu) * (σ - y 1) = y 0 := by
    nlinarith
  let w : Fin 4 → ℝ := fun i =>
    match i with
    | 0 => (1 - lam) * (1 - mu)
    | 1 => lam * (1 - mu)
    | 2 => lam * mu
    | 3 => (1 - lam) * mu
  let z : Fin 4 → Fin 3 → ℝ :=
    ![![σ, 0, 0], ![1, σ - 1, 0], ![0, σ - 1, 1], ![0, 0, σ]]
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact mul_nonneg (sub_nonneg.mpr hlam_le) (sub_nonneg.mpr hmu_le)
    · exact mul_nonneg hlam_nonneg (sub_nonneg.mpr hmu_le)
    · exact mul_nonneg hlam_nonneg hmu_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hlam_le) hmu_nonneg
  have hw_sum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [w]
    ring
  have hz_mem :
      ∀ i, z i ∈ ({![σ, 0, 0], ![1, σ - 1, 0], ![0, σ - 1, 1], ![0, 0, σ]} :
        Set (Fin 3 → ℝ)) := by
    intro i
    fin_cases i <;> simp [z]
  have hrepr : ∑ i, w i • z i = y := by
    ext i
    fin_cases i
    · rw [Fin.sum_univ_four]
      dsimp [w, z]
      calc
        ((1 - lam) * (1 - mu)) * σ + (lam * (1 - mu)) * 1 + (lam * mu) * 0 +
              ((1 - lam) * mu) * 0
            = (1 - mu) * ((1 - lam) * σ + lam) := by ring
        _ = (1 - mu) * (σ - y 1) := by rw [hbalance]
        _ = y 0 := hmu_comp
    · rw [Fin.sum_univ_four]
      dsimp [w, z]
      calc
        ((1 - lam) * (1 - mu)) * 0 + (lam * (1 - mu)) * (σ - 1) + (lam * mu) * (σ - 1) +
              ((1 - lam) * mu) * 0
            = lam * (σ - 1) := by ring
        _ = y 1 := hlam_eq
    · rw [Fin.sum_univ_four]
      dsimp [w, z]
      calc
        ((1 - lam) * (1 - mu)) * 0 + (lam * (1 - mu)) * 0 + (lam * mu) * 1 +
              ((1 - lam) * mu) * σ
            = mu * ((1 - lam) * σ + lam) := by ring
        _ = mu * (σ - y 1) := by rw [hbalance]
        _ = y 2 := hmu_eq
  exact mem_convexHull_of_exists_fintype w z hw_nonneg hw_sum hz_mem hrepr

/-- The nonbasic corner is convex because each of its five linear inequalities is preserved
by convex combinations. -/
lemma convex_nonbasicCorner : Convex ℝ nonbasicCorner := by
  intro x hx y hy a b ha hb hab
  rw [mem_nonbasicCorner_iff] at hx hy ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Coordinatewise nonnegativity is preserved under convex combinations.
    exact add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1)
  · -- The same coordinatewise argument handles the second coordinate.
    exact add_nonneg (smul_nonneg ha hx.2.1) (smul_nonneg hb hy.2.1)
  · -- And likewise for the third coordinate.
    exact add_nonneg (smul_nonneg ha hx.2.2.1) (smul_nonneg hb hy.2.2.1)
  · -- The bridge inequality `1 ≤ x₄ + x₈` is linear in the point.
    have hpair :
        (a • x + b • y) 0 + (a • x + b • y) 2 =
          a * (x 0 + x 2) + b * (y 0 + y 2) := by
      simp
      ring
    rw [hpair]
    have hax : a ≤ a * (x 0 + x 2) := by
      have hmul := mul_le_mul_of_nonneg_left hx.2.2.2.1 ha
      simpa using hmul
    have hby : b ≤ b * (y 0 + y 2) := by
      have hmul := mul_le_mul_of_nonneg_left hy.2.2.2.1 hb
      simpa using hmul
    nlinarith [hax, hby, hab]
  · -- The total-sum inequality is also linear.
    have hsum :
        (a • x + b • y) 0 + (a • x + b • y) 1 + (a • x + b • y) 2 =
          a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by
      simp
      ring
    rw [hsum]
    have hax : 3 * a ≤ a * (x 0 + x 1 + x 2) := by
      have hmul := mul_le_mul_of_nonneg_left hx.2.2.2.2 ha
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have hby : 3 * b ≤ b * (y 0 + y 1 + y 2) := by
      have hmul := mul_le_mul_of_nonneg_left hy.2.2.2.2 hb
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    nlinarith [hax, hby, hab]

/-- Every point of the nonbasic corner is in the projected lattice hull by decomposition
into the four vertices of its fixed-sum slice and interpolation between adjacent `3n` levels. -/
private lemma nonbasicCorner_subset_convexHull_projectedLattice :
    nonbasicCorner ⊆ convexHull ℝ projectedLattice := by
  intro y hy
  let σ : ℝ := y 0 + y 1 + y 2
  have hσ : y 0 + y 1 + y 2 = σ := rfl
  have hySlice :
      y ∈ convexHull ℝ
        ({![σ, 0, 0], ![1, σ - 1, 0], ![0, σ - 1, 1], ![0, 0, σ]} : Set (Fin 3 → ℝ)) := by
    -- First reduce the corner point to the convex hull of its four fixed-sum slice vertices.
    exact mem_convexHull_sliceVertices hy hσ
  rw [mem_nonbasicCorner_iff] at hy
  let n : ℕ := ⌊σ / 3⌋₊
  have hn : 0 < n := by
    -- The lower bound `3 ≤ σ` forces the floor index to be positive.
    have hσthird_one : 1 ≤ σ / 3 := by
      dsimp [σ]
      nlinarith [hy.2.2.2.2]
    simpa [n] using (Nat.floor_pos.mpr hσthird_one)
  have hleft : (3 * n : ℝ) ≤ σ := by
    -- The floor value gives the lower adjacent `3n` level.
    have hσthird_nonneg : 0 ≤ σ / 3 := by
      dsimp [σ]
      nlinarith [hy.2.2.2.2]
    have hfloor : (n : ℝ) ≤ σ / 3 := by
      simpa [n] using (Nat.floor_le hσthird_nonneg : ((⌊σ / 3⌋₊ : ℕ) : ℝ) ≤ σ / 3)
    nlinarith
  have hright : σ ≤ (3 * (n + 1) : ℝ) := by
    -- The strict upper floor bound gives the next adjacent `3(n+1)` level.
    have hfloor : σ / 3 < (n : ℝ) + 1 := by
      simpa [n] using (Nat.lt_floor_add_one (σ / 3))
    nlinarith
  rcases sliceVertices_mem_convexHull_of_adjacentThreeLevels hn hleft hright with
    ⟨hσAxis, hσUpper, hσLifted, hσAxisLifted⟩
  have hsliceSubset :
      ({![σ, 0, 0], ![1, σ - 1, 0], ![0, σ - 1, 1], ![0, 0, σ]} : Set (Fin 3 → ℝ)) ⊆
        convexHull ℝ projectedLattice := by
    intro x hx
    have hx' :
        x = ![σ, 0, 0] ∨
          x = ![1, σ - 1, 0] ∨ x = ![0, σ - 1, 1] ∨ x = ![0, 0, σ] := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
    rcases hx' with rfl | rfl | rfl | rfl
    · exact hσAxis
    · exact hσUpper
    · exact hσLifted
    · exact hσAxisLifted
  -- The four vertices of the fixed-sum slice lie in the projected lattice hull.
  exact (convexHull_min hsliceSubset (convex_convexHull ℝ projectedLattice)) hySlice

/-- The five nonbasic inequalities describe exactly the image of the tableau corner polyhedron
under projection onto `(x₄, x₆, x₈)`. -/
theorem nonbasicCorner_eq_nonbasicProjection_image :
    nonbasicCorner =
      nonbasicProjection '' tableauCorner := by
  -- Identify the inequality polyhedron with the convex hull of the projected lattice.
  rw [nonbasicImage_eq_convexHull_projectedLattice]
  refine Set.Subset.antisymm nonbasicCorner_subset_convexHull_projectedLattice ?_
  -- The reverse inclusion is the easy convexity direction: the corner contains the projected
  -- lattice and is itself convex.
  exact convexHull_min projectedLattice_subset_nonbasicCorner convex_nonbasicCorner

/-- The simplex of nonnegative triples of modular coordinates `(x₆, x₇, x₈)`
with coordinate sum `2k`. -/
def evenSumSimplex (k : ℕ) : Set (Fin 3 → ℝ) :=
  {x | (∀ i : Fin 3, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = (2 * k : ℝ)}

/-- Membership in the simplex of level `k` is equivalent to coordinatewise nonnegativity
and coordinate sum `2k`. -/
theorem mem_evenSumSimplex_iff (k : ℕ) (x : Fin 3 → ℝ) :
    x ∈ evenSumSimplex k ↔
      (∀ i : Fin 3, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = (2 * k : ℝ) :=
  Iff.rfl

/-- The corner polyhedron in modular coordinates `(x₆, x₇, x₈)` consists of
nonnegative triples with coordinate sum at least two. -/
def modularCorner : Set (Fin 3 → ℝ) :=
  {x | (∀ i : Fin 3, 0 ≤ x i) ∧ (2 : ℝ) ≤ x 0 + x 1 + x 2}

/-- A triple belongs to the modular corner polyhedron exactly when its coordinates are
nonnegative and their sum is at least two. -/
theorem mem_modularCorner_iff (x : Fin 3 → ℝ) :
    x ∈ modularCorner ↔
      (∀ i : Fin 3, 0 ≤ x i) ∧ (2 : ℝ) ≤ x 0 + x 1 + x 2 :=
  Iff.rfl

/-- At a positive level `k`, each point of the simplex is a convex combination of the
three axis points at coordinate sum `2k`, and hence belongs to the convex hull of any set
containing these axis points at every positive level. -/
lemma mem_convexHull_of_mem_evenSumSimplex
    {M : Set (Fin 3 → ℝ)}
    {k : ℕ}
    (hk : 0 < k)
    {x : Fin 3 → ℝ}
    (hx : x ∈ evenSumSimplex k)
    (haxis₁ : ∀ k : ℕ, 0 < k → ![(2 * k : ℝ), 0, 0] ∈ M)
    (haxis₂ : ∀ k : ℕ, 0 < k → ![0, (2 * k : ℝ), 0] ∈ M)
    (haxis₃ : ∀ k : ℕ, 0 < k → ![0, 0, (2 * k : ℝ)] ∈ M) :
    x ∈ convexHull ℝ M := by
  rw [mem_evenSumSimplex_iff] at hx
  let w : Fin 3 → ℝ := fun i ↦ x i / (2 * k : ℝ)
  let axis : Fin 3 → Fin 3 → ℝ := fun i ↦ (2 * k : ℝ) • Pi.single i (1 : ℝ)
  have hkR_pos : (0 : ℝ) < (2 * k : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast Nat.succ_le_of_lt hk]
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    -- The simplex inequalities make the barycentric weights nonnegative.
    intro i
    exact div_nonneg (hx.1 i) hkR_pos.le
  have hw_sum : ∑ i, w i = 1 := by
    -- The fixed-sum equation says the barycentric weights add up to `1`.
    rw [Fin.sum_univ_three]
    dsimp [w]
    field_simp [hkR_pos.ne']
    linarith [hx.2]
  have haxis0 : axis 0 = ![(2 * k : ℝ), 0, 0] := by
    ext j
    fin_cases j <;> simp [axis]
  have haxis1 : axis 1 = ![0, (2 * k : ℝ), 0] := by
    ext j
    fin_cases j <;> simp [axis]
  have haxis2 : axis 2 = ![0, 0, (2 * k : ℝ)] := by
    ext j
    fin_cases j <;> simp [axis]
  have haxis_mem : ∀ i, axis i ∈ M := by
    -- The three support points are exactly the assumed axis points.
    intro i
    fin_cases i
    · exact haxis0.symm ▸ haxis₁ k hk
    · exact haxis1.symm ▸ haxis₂ k hk
    · exact haxis2.symm ▸ haxis₃ k hk
  have hweight_mul : ∀ i, w i * (2 * k : ℝ) = x i := by
    -- Each barycentric weight rescales the corresponding axis point back to `x i`.
    intro i
    dsimp [w]
    field_simp [hkR_pos.ne']
  have hrepr : ∑ i, w i • axis i = x := by
    -- Summing the rescaled coordinate basis vectors reconstructs `x`.
    calc
      ∑ i, w i • axis i = ∑ i, x i • Pi.single i (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        calc
          w i • axis i = (w i * (2 * k : ℝ)) • Pi.single i (1 : ℝ) := by
              simp [axis, smul_smul]
          _ = x i • Pi.single i (1 : ℝ) := by
              rw [hweight_mul i]
      _ = x := by
        simpa using (pi_eq_sum_univ' x).symm
  exact mem_convexHull_of_exists_fintype w axis hw_nonneg hw_sum haxis_mem hrepr

/-- Every real number `σ ≥ 2` lies between two adjacent even levels `2n` and
`2(n + 1)` with `n > 0`. -/
lemma exists_adjacentEvenLevels
    {σ : ℝ} (hσ : (2 : ℝ) ≤ σ) :
    ∃ n : ℕ, 0 < n ∧ (2 * n : ℝ) ≤ σ ∧ σ ≤ (2 * (n + 1) : ℝ) := by
  let n : ℕ := ⌊σ / 2⌋₊
  refine ⟨n, ?_, ?_, ?_⟩
  · -- The lower bound `σ ≥ 2` guarantees that the lower even level is positive.
    have hσhalf_one : (1 : ℝ) ≤ σ / 2 := by
      linarith
    simpa [n] using (Nat.floor_pos.mpr hσhalf_one)
  · -- The floor gives the lower adjacent level.
    have hσhalf_nonneg : 0 ≤ σ / 2 := by
      linarith
    have hfloor : (n : ℝ) ≤ σ / 2 := by
      simpa [n] using (Nat.floor_le hσhalf_nonneg : ((⌊σ / 2⌋₊ : ℕ) : ℝ) ≤ σ / 2)
    nlinarith
  · -- The strict upper floor bound gives the next adjacent even level.
    have hfloor : σ / 2 < (n : ℝ) + 1 := by
      simpa [n] using (Nat.lt_floor_add_one (σ / 2))
    nlinarith

/-- A nonnegative triple with coordinate sum in the closed strip from `2n` to
`2(n + 1)` for positive `n` lies in the convex hull of any set containing the three
axis points at every positive even level. -/
lemma mem_convexHull_of_evenSumStrip
    {M : Set (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ}
    {n : ℕ}
    (hx_nonneg : ∀ i : Fin 3, 0 ≤ x i)
    (hn : 0 < n)
    (hleft : (2 * n : ℝ) ≤ x 0 + x 1 + x 2)
    (hright : x 0 + x 1 + x 2 ≤ (2 * (n + 1) : ℝ))
    (haxis₁ : ∀ k : ℕ, 0 < k → ![(2 * k : ℝ), 0, 0] ∈ M)
    (haxis₂ : ∀ k : ℕ, 0 < k → ![0, (2 * k : ℝ), 0] ∈ M)
    (haxis₃ : ∀ k : ℕ, 0 < k → ![0, 0, (2 * k : ℝ)] ∈ M) :
    x ∈ convexHull ℝ M := by
  let σ : ℝ := x 0 + x 1 + x 2
  have hσ_pos : 0 < σ := by
    -- The strip starts above the first even level, so the normalization denominator is positive.
    have hn_one : (1 : ℝ) ≤ n := by
      exact_mod_cast Nat.succ_le_of_lt hn
    dsimp [σ]
    nlinarith
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  let lower : Fin 3 → ℝ := ((2 * n : ℝ) / σ) • x
  let upper : Fin 3 → ℝ := ((2 * (n + 1) : ℝ) / σ) • x
  have hsum_one :
      x 0 * (x 0 + x 1 + x 2)⁻¹ +
        x 1 * (x 0 + x 1 + x 2)⁻¹ +
        x 2 * (x 0 + x 1 + x 2)⁻¹ = 1 := by
    -- The coordinate sum becomes `1` after multiplying by its reciprocal.
    have hmul_inv :
        (x 0 + x 1 + x 2) * (x 0 + x 1 + x 2)⁻¹ = (1 : ℝ) := by
      simpa [div_eq_mul_inv] using
        (div_self hσ_ne : (x 0 + x 1 + x 2) / (x 0 + x 1 + x 2) = (1 : ℝ))
    simpa [add_mul, mul_add, add_assoc, add_left_comm, add_comm] using hmul_inv
  have hlower_mem_simplex : lower ∈ evenSumSimplex n := by
    rw [mem_evenSumSimplex_iff]
    refine ⟨?_, ?_⟩
    · -- Scaling by the lower adjacent-even level preserves nonnegativity.
      intro i
      have hcoeff_nonneg : 0 ≤ (2 * n : ℝ) / σ := by
        exact div_nonneg (by positivity) hσ_pos.le
      simpa [lower] using mul_nonneg hcoeff_nonneg (hx_nonneg i)
    · -- The coordinate sum is normalized to the lower even level `2n`.
      dsimp [lower, σ]
      calc
        (2 * n : ℝ) / (x 0 + x 1 + x 2) * x 0 +
            (2 * n : ℝ) / (x 0 + x 1 + x 2) * x 1 +
            (2 * n : ℝ) / (x 0 + x 1 + x 2) * x 2
            = (2 * n : ℝ) *
                (x 0 * (x 0 + x 1 + x 2)⁻¹ +
                  x 1 * (x 0 + x 1 + x 2)⁻¹ +
                  x 2 * (x 0 + x 1 + x 2)⁻¹) := by
                ring
        _ = (2 * n : ℝ) := by
              rw [hsum_one, mul_one]
  have hupper_mem_simplex : upper ∈ evenSumSimplex (n + 1) := by
    rw [mem_evenSumSimplex_iff]
    refine ⟨?_, ?_⟩
    · -- Scaling by the upper adjacent-even level preserves nonnegativity.
      intro i
      have hcoeff_nonneg : 0 ≤ (2 * (n + 1) : ℝ) / σ := by
        exact div_nonneg (by positivity) hσ_pos.le
      simpa [upper] using mul_nonneg hcoeff_nonneg (hx_nonneg i)
    · -- The coordinate sum is normalized to the upper even level `2(n + 1)`.
      dsimp [upper, σ]
      calc
        (2 * (n + 1) : ℝ) / (x 0 + x 1 + x 2) * x 0 +
            (2 * (n + 1) : ℝ) / (x 0 + x 1 + x 2) * x 1 +
            (2 * (n + 1) : ℝ) / (x 0 + x 1 + x 2) * x 2
            = (2 * (n + 1) : ℝ) *
                (x 0 * (x 0 + x 1 + x 2)⁻¹ +
                  x 1 * (x 0 + x 1 + x 2)⁻¹ +
                  x 2 * (x 0 + x 1 + x 2)⁻¹) := by
                ring
        _ = (2 * ↑(n + 1) : ℝ) := by
              rw [hsum_one]
              norm_num
  have hlower_mem_hull : lower ∈ convexHull ℝ M := by
    exact
      mem_convexHull_of_mem_evenSumSimplex hn hlower_mem_simplex
        haxis₁ haxis₂ haxis₃
  have hupper_mem_hull : upper ∈ convexHull ℝ M := by
    exact
      mem_convexHull_of_mem_evenSumSimplex (Nat.succ_pos n) hupper_mem_simplex
        haxis₁ haxis₂ haxis₃
  let a : ℝ := ((2 * (n + 1) : ℝ) - σ) / 2
  let b : ℝ := (σ - (2 * n : ℝ)) / 2
  have ha_nonneg : 0 ≤ a := by
    -- The strip bounds make the lower-level coefficient nonnegative.
    dsimp [a, σ]
    linarith
  have hb_nonneg : 0 ≤ b := by
    -- The strip bounds make the upper-level coefficient nonnegative.
    dsimp [b, σ]
    linarith
  have hab : a + b = 1 := by
    -- The strip coefficients form a convex pair.
    dsimp [a, b]
    ring
  have hcoeff :
      a * ((2 * n : ℝ) / σ) + b * ((2 * (n + 1) : ℝ) / σ) = 1 := by
    -- These coefficients reconstruct the original point from the two normalized simplex points.
    dsimp [a, b]
    field_simp [hσ_ne]
    ring
  have hrepr : a • lower + b • upper = x := by
    calc
      a • lower + b • upper
          = (a * ((2 * n : ℝ) / σ)) • x + (b * ((2 * (n + 1) : ℝ) / σ)) • x := by
              simp [lower, upper, smul_smul]
      _ = (a * ((2 * n : ℝ) / σ) + b * ((2 * (n + 1) : ℝ) / σ)) • x := by
            rw [add_smul]
      _ = x := by
            rw [hcoeff, one_smul]
  have hcombo : a • lower + b • upper ∈ convexHull ℝ M := by
    -- Convexity of the hull closes the argument once both normalized points lie in it.
    exact
      (convex_iff_add_mem.mp (convex_convexHull ℝ M))
        hlower_mem_hull hupper_mem_hull ha_nonneg hb_nonneg hab
  simpa [hrepr] using hcombo

/-- The affine change of variables from `(x₁, x₂, x₃)` to the three modular-space
coordinates `(x₆, x₇, x₈)` of the corner polyhedron. -/
noncomputable def originalToModular : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (Matrix.of
      ![
        ![(0 : ℝ), 1, -(1 / 2 : ℝ)],
        ![-1, 0, -(1 / 2 : ℝ)],
        ![1, -1, -1]
      ])).toAffineMap +ᵥ
    AffineMap.const ℝ (Fin 3 → ℝ) ![(0 : ℝ), 1, 1]

/-- The modular coordinates are `x₂ - x₃ / 2`, `1 - x₁ - x₃ / 2`, and
`1 + x₁ - x₂ - x₃`, in that order. -/
@[simp] theorem originalToModular_apply (x : Fin 3 → ℝ) :
    originalToModular x =
      ![
        x 1 - x 2 / 2,
        1 - x 0 - x 2 / 2,
        1 + x 0 - x 1 - x 2
      ] :=
  by
    rw [originalToModular, AffineMap.vadd_apply, LinearMap.coe_toAffineMap,
      Matrix.toLin'_apply, AffineMap.const_apply]
    funext i
    rw [Pi.vadd_apply', vadd_eq_add]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring_nf

/-- Pulling back membership in the modular corner along `originalToModular`
gives the four defining inequalities in the original variables `(x₁, x₂, x₃)`. -/
theorem originalToModular_mem_modularCorner_iff (x : Fin 3 → ℝ) :
    originalToModular x ∈ modularCorner ↔
      x 2 ≤ 0 ∧
      x 2 ≤ 2 * x 1 ∧
      2 * x 0 + x 2 ≤ 2 ∧
      -x 0 + x 1 + x 2 ≤ 1 := by
  rw [mem_modularCorner_iff, originalToModular_apply]
  constructor
  · rintro ⟨hx_nonneg, hsum⟩
    have hx0 : 0 ≤ x 1 - x 2 / 2 := by simpa using hx_nonneg 0
    have hx1 : 0 ≤ 1 - x 0 - x 2 / 2 := by simpa using hx_nonneg 1
    have hx2 : 0 ≤ 1 + x 0 - x 1 - x 2 := by simpa using hx_nonneg 2
    have hsum' :
        2 ≤
          (x 1 - x 2 / 2) + (1 - x 0 - x 2 / 2) + (1 + x 0 - x 1 - x 2) := by
      simpa using hsum
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hx₂_nonpos, hx₁, hx₀, hmix⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change 0 ≤ x 1 - x 2 / 2
        linarith
      · change 0 ≤ 1 - x 0 - x 2 / 2
        linarith
      · change 0 ≤ 1 + x 0 - x 1 - x 2
        linarith
    · change 2 ≤
        ![x 1 - x 2 / 2, 1 - x 0 - x 2 / 2, 1 + x 0 - x 1 - x 2] 0 +
          ![x 1 - x 2 / 2, 1 - x 0 - x 2 / 2, 1 + x 0 - x 1 - x 2] 1 +
            ![x 1 - x 2 / 2, 1 - x 0 - x 2 / 2, 1 + x 0 - x 1 - x 2] 2
      simp
      linarith

/-- If a set `M` of modular triples is contained in the union of the positive even-sum
simplices and contains the three axis points at every positive even level, then its real convex
hull is the corner polyhedron `{x ∈ ℝ_+^3 | 2 ≤ x₆ + x₇ + x₈}`. -/
theorem modularCorner_eq_convexHull
    (M : Set (Fin 3 → ℝ))
    (hsubset : ∀ ⦃x : Fin 3 → ℝ⦄, x ∈ M → ∃ k : ℕ, 0 < k ∧ x ∈ evenSumSimplex k)
    (haxis₁ : ∀ k : ℕ, 0 < k → ![(2 * k : ℝ), 0, 0] ∈ M)
    (haxis₂ : ∀ k : ℕ, 0 < k → ![0, (2 * k : ℝ), 0] ∈ M)
    (haxis₃ : ∀ k : ℕ, 0 < k → ![0, 0, (2 * k : ℝ)] ∈ M) :
    modularCorner = convexHull ℝ M := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [mem_modularCorner_iff] at hx
    obtain ⟨n, hn, hleft, hright⟩ := exists_adjacentEvenLevels hx.2
    -- A modular-corner point lies in one adjacent-even strip, hence in the hull.
    exact mem_convexHull_of_evenSumStrip hx.1 hn hleft hright haxis₁ haxis₂ haxis₃
  · -- The convex corner contains the generating set.
    refine convexHull_min ?_ ?_
    · intro x hxM
      rcases hsubset hxM with ⟨k, hk, hkx⟩
      rw [mem_evenSumSimplex_iff] at hkx
      rw [mem_modularCorner_iff]
      refine ⟨hkx.1, ?_⟩
      have hk_one : (1 : ℝ) ≤ k := by
        exact_mod_cast Nat.succ_le_of_lt hk
      nlinarith [hkx.2]
    · intro x hx y hy a b ha hb hab
      rw [mem_modularCorner_iff] at hx hy ⊢
      refine ⟨?_, ?_⟩
      · -- Coordinatewise nonnegativity is preserved by convex combinations.
        intro i
        exact add_nonneg (smul_nonneg ha (hx.1 i)) (smul_nonneg hb (hy.1 i))
      · -- The lower bound on the coordinate sum is linear as well.
        have hsum :
            (a • x + b • y) 0 + (a • x + b • y) 1 + (a • x + b • y) 2 =
              a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by
          simp
          ring
        rw [hsum]
        nlinarith [hx.2, hy.2]

/-- Under `originalToModular`, the original-coordinate corner polyhedron is the
preimage of the modular corner. It is cut out by
`x₃ ≤ 0`, `x₂ - 1/2 x₃ ≥ 0`, `x₁ + 1/2 x₃ ≤ 1`, and `-x₁ + x₂ + x₃ ≤ 1`. -/
theorem originalCorner_eq_preimage_modularCorner :
    originalCorner =
      originalToModular ⁻¹' modularCorner := by
  ext x
  -- Both sides are the same four inequalities after rewriting the preimage membership.
  rw [Set.mem_preimage, mem_originalCorner_iff,
    originalToModular_mem_modularCorner_iff]

end ReasLib.Optimization.IntegerProgramming.ThreeVariableCorner
