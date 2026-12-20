/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
public import ReasLib.Optimization.MixedInteger

/-!
# Integer points and integer hulls

The integer points of a set in `ℝ^n` are its intersection with the
embedded integer lattice. Inside the unit box they are exactly the
binary points. The integer hull is their real convex hull, which lies
in the affine span of the original set and is nonempty exactly when
there is an integer point.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.2.
-/

open scoped IntegerVectorNotation

public section

namespace IntegerHull

variable {n : ℕ}

/-- The pure-integer points of a set `P ⊆ ℝ^n` are its intersection with the embedded integer
lattice. -/
@[expose] def points (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ ℤ^n

/-- A point belongs to the pure-integer points of `P` exactly when it is in `P` and in the
embedded integer lattice. -/
theorem mem_points_iff {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ points P ↔ x ∈ P ∧ x ∈ ℤ^n :=
  Iff.rfl

/-- Membership in `points P` is equivalently feasibility in `P` together with
integrality of every coordinate. -/
theorem mem_points_iff_forall
    {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ points P ↔ x ∈ P ∧ ∀ i, ∃ z : ℤ, x i = (z : ℝ) := by
  rw [mem_points_iff, mem_integerVectors_iff_forall]
  simp [Set.mem_range, eq_comm]

/-- If every point of `P` lies in the full unit box, its pure-integer points are exactly its
binary points. -/
theorem points_eq_zero_one_points_of_subset_unitBox {P : Set (Fin n → ℝ)}
    (hP : P ⊆ prefix_unit_box (Nat.le_refl n)) :
    points P = zero_one_points (Nat.le_refl n) P := by
  ext x
  rw [mem_points_iff_forall, mem_zero_one_points_iff]
  change (x ∈ P ∧ ∀ i, ∃ z : ℤ, x i = (z : ℝ)) ↔
    (x ∈ P ∧ ∀ i : Fin n, x i = 0 ∨ x i = 1)
  constructor
  · rintro ⟨hx, hInt⟩
    refine ⟨hx, fun i ↦ ?_⟩
    obtain ⟨z, hz⟩ := hInt i
    have hBounds : 0 ≤ x i ∧ x i ≤ 1 :=
      (mem_prefix_unit_box_iff (Nat.le_refl n) x).1 (hP hx) i
    rw [hz] at hBounds
    have hNonneg : 0 ≤ z := by exact_mod_cast hBounds.1
    have hLeOne : z ≤ 1 := by exact_mod_cast hBounds.2
    have hBinary : z = 0 ∨ z = 1 := by omega
    rcases hBinary with hZero | hOne
    · left
      simpa [hZero] using hz
    · right
      simpa [hOne] using hz
  · rintro ⟨hx, hBinary⟩
    refine ⟨hx, fun i ↦ ?_⟩
    rcases hBinary i with hZero | hOne
    · exact ⟨0, by simpa using hZero⟩
    · exact ⟨1, by simpa using hOne⟩

/-- The pure-integer hull of `P` is the convex hull of its pure-integer points. -/
@[expose] def hull (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (points P)

/-- The pure-integer hull of `P` is the convex hull of its intersection with the embedded
integer lattice. -/
theorem hull_eq_convexHull (P : Set (Fin n → ℝ)) :
    hull P = convexHull ℝ (P ∩ ℤ^n) :=
  rfl

/-- The integer hull is nonempty exactly when the underlying integer point set is nonempty. -/
lemma hull_nonempty_iff
    (P : Set (Fin n → ℝ)) :
    (IntegerHull.hull P).Nonempty ↔ (IntegerHull.points P).Nonempty := by
  -- The pure-integer hull is a convex hull, and convex hulls are nonempty exactly when their
  -- generating set is nonempty.
  rw [IntegerHull.hull_eq_convexHull]
  exact convexHull_nonempty_iff

/-- If the affine span of `P` contains no point of the embedded integer lattice, then the
integer hull of `P` is empty. -/
theorem hull_eq_empty_of_no_affine_integer_point
    (P : Set (Fin n → ℝ))
    (h : ¬ ((affineSpan ℝ P : Set (Fin n → ℝ)) ∩ integerVectors n).Nonempty) :
    hull P = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro x hx
  obtain ⟨y, hy⟩ := (hull_nonempty_iff P).mp ⟨x, hx⟩
  obtain ⟨hyP, hyInt⟩ := mem_points_iff.mp hy
  exact h ⟨y, subset_affineSpan ℝ P hyP, hyInt⟩

/-- The integer hull of `P` is contained in the affine span of `P`. -/
lemma hull_subset_affineSpan
    (P : Set (Fin n → ℝ)) :
    IntegerHull.hull P ⊆ (affineSpan ℝ P : Set (Fin n → ℝ)) := by
  rw [IntegerHull.hull_eq_convexHull]
  -- The generators already lie in `P`, hence inside `aff(P)`, and convexity closes the hull.
  refine convexHull_min ?_ (show Convex ℝ (affineSpan ℝ P : Set (Fin n → ℝ)) from
    (affineSpan ℝ P).convex)
  intro x hx
  exact subset_affineSpan ℝ P hx.1

end IntegerHull
