/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Gomory's corner relaxation

Starting with rational tableau equations and integrality on a prefix of
the coordinates, Gomory's corner relaxation retains nonnegativity on the
nonbasic variables and drops it on the basic variables. The corner polyhedron
is the convex hull of this relaxation and contains every globally
nonnegative mixed-integer tableau point.
-/

open scoped BigOperators

public section

namespace ReasLib.Optimization.IntegerProgramming.CornerPolyhedron

variable {n p : ℕ}

/-- The complement in `Fin n` of the basic indices embedded from `Fin p`. -/
def cornerNonbasicIndices (hp : p ≤ n) (B : Finset (Fin p)) : Finset (Fin n) :=
  Finset.univ \ B.image (Fin.castLEEmb hp)

/-- Membership in the nonbasic index set is exclusion from the embedded basic set. -/
@[simp] theorem memCornerNonbasicIndicesIff
    (hp : p ≤ n) (B : Finset (Fin p)) (j : Fin n) :
    j ∈ cornerNonbasicIndices hp B ↔ j ∉ B.image (Fin.castLEEmb hp) := by
  simp [cornerNonbasicIndices]

/-- The set of real vectors whose first `p` coordinates are integral. -/
def mixedIntegerPrefixLattice (hp : p ≤ n) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin p, ∃ z : ℤ, x (Fin.castLE hp i) = (z : ℝ)}

/-- Membership in the prefix lattice is coordinatewise integrality on the first `p` coordinates. -/
@[simp] theorem memMixedIntegerPrefixLatticeIff
    (hp : p ≤ n) (x : Fin n → ℝ) :
    x ∈ mixedIntegerPrefixLattice hp ↔
      ∀ i : Fin p, ∃ z : ℤ, x (Fin.castLE hp i) = (z : ℝ) := Iff.rfl

/-- A point belongs to the full prefix lattice in two dimensions exactly when it is the
coordinatewise real cast of an integral vector. -/
theorem memFullPrefixLatticeIff
    (x : Fin 2 → ℝ) :
    x ∈ mixedIntegerPrefixLattice (le_rfl : 2 ≤ 2) ↔
      ∃ z : Fin 2 → ℤ, x = fun i ↦ (z i : ℝ) := by
  rw [memMixedIntegerPrefixLatticeIff]
  change (∀ i : Fin 2, ∃ z : ℤ, x i = (z : ℝ)) ↔ _
  constructor
  · intro hx
    classical
    refine ⟨fun i ↦ Classical.choose (hx i), ?_⟩
    funext i
    exact Classical.choose_spec (hx i)
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩

/-- The rational tableau equations for the basic indices. -/
def tableauEquations
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ) : Set (Fin n → ℝ) :=
  {x |
    ∀ i ∈ B,
      x (Fin.castLE hp i) =
        (barb i : ℝ) -
          ∑ j ∈ cornerNonbasicIndices hp B, (barA i j : ℝ) * x j}

/-- Membership in the tableau-equation set is exactly its defining system. -/
@[simp] theorem memTableauEquationsIff
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ)
    (x : Fin n → ℝ) :
    x ∈ tableauEquations hp B barA barb ↔
      ∀ i ∈ B,
        x (Fin.castLE hp i) =
          (barb i : ℝ) -
            ∑ j ∈ cornerNonbasicIndices hp B, (barA i j : ℝ) * x j := Iff.rfl

/-- The mixed-integer tableau feasible set with global nonnegativity. -/
def tableauMixedIntegerSet
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ) : Set (Fin n → ℝ) :=
  tableauEquations hp B barA barb ∩
    (mixedIntegerPrefixLattice hp ∩ {x | ∀ j : Fin n, 0 ≤ x j})

/-- Membership in the mixed-integer tableau set combines equations, integrality, and nonnegativity. -/
@[simp] theorem memTableauMixedIntegerSetIff
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ)
    (x : Fin n → ℝ) :
    x ∈ tableauMixedIntegerSet hp B barA barb ↔
      (∀ i ∈ B,
        x (Fin.castLE hp i) =
          (barb i : ℝ) -
            ∑ j ∈ cornerNonbasicIndices hp B, (barA i j : ℝ) * x j) ∧
        x ∈ mixedIntegerPrefixLattice hp ∧
        ∀ j : Fin n, 0 ≤ x j := Iff.rfl

/-- Gomory's corner relaxation imposes nonnegativity only on nonbasic coordinates. -/
def gomoryCornerRelaxation
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ) : Set (Fin n → ℝ) :=
  tableauEquations hp B barA barb ∩
    (mixedIntegerPrefixLattice hp ∩ {x | ∀ j ∈ cornerNonbasicIndices hp B, 0 ≤ x j})

/-- Membership in Gomory's relaxation combines equations, integrality, and nonbasic nonnegativity. -/
@[simp] theorem memGomoryCornerRelaxationIff
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ)
    (x : Fin n → ℝ) :
    x ∈ gomoryCornerRelaxation hp B barA barb ↔
      (∀ i ∈ B,
        x (Fin.castLE hp i) =
          (barb i : ℝ) -
            ∑ j ∈ cornerNonbasicIndices hp B, (barA i j : ℝ) * x j) ∧
        x ∈ mixedIntegerPrefixLattice hp ∧
        ∀ j ∈ cornerNonbasicIndices hp B, 0 ≤ x j := Iff.rfl

/-- The corner polyhedron is the real convex hull of Gomory's corner relaxation. -/
def cornerPolyhedron
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ) : Set (Fin n → ℝ) :=
  convexHull ℝ (gomoryCornerRelaxation hp B barA barb)

/-- The corner-polyhedron construction unfolds to the convex hull of the relaxation. -/
theorem cornerPolyhedronEqConvexHull
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ) :
    cornerPolyhedron hp B barA barb =
      convexHull ℝ (gomoryCornerRelaxation hp B barA barb) := by
  unfold cornerPolyhedron
  rfl

/-- Every globally nonnegative feasible tableau point lies in the corner polyhedron. -/
theorem tableauMixedIntegerSetSubsetCornerPolyhedron
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ) :
    tableauMixedIntegerSet hp B barA barb ⊆ cornerPolyhedron hp B barA barb := by
  intro x hx
  apply subset_convexHull ℝ (gomoryCornerRelaxation hp B barA barb)
  rcases hx with ⟨hx_eq, hx_int, hx_nonneg⟩
  exact ⟨hx_eq, hx_int, fun j _ ↦ hx_nonneg j⟩

end ReasLib.Optimization.IntegerProgramming.CornerPolyhedron
