/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Lattice points on integer hyperplanes

An integer normal and a rational level define a real dot-product
hyperplane. A Bézout relation for the entries of the normal gives a
lattice point at every integer level by scaling the Bézout vector.
In positive dimension, normals whose entries generate the unit ideal
satisfy this condition.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 1 and 9.
-/

@[expose] public section

variable {n : ℕ}

/-- The real dot-product level set `v^T x = rhs` with integer normal `v` and rational level
`rhs`, both interpreted over the reals. -/
abbrev integer_hyperplane
    (v : Fin n → ℤ)
    (rhs : ℚ) : Set (Fin n → ℝ) :=
  linear_hyperplane (Int.cast ∘ v) (rhs : ℝ)

/-- A Bézout relation for the integer coefficients `a` produces an integer point on
every hyperplane with normal `a` and integral level `b`, by scaling the Bézout
coefficients by `b`. -/
theorem integer_points_on_hyperplane_of_bezout
    {n : ℕ} (a : Fin n → ℤ)
    (hbezout : ∃ u : Fin n → ℤ, Finset.univ.sum (fun i => a i * u i) = 1)
    (b : ℤ) :
    ∃ x : Fin n → ℤ, Finset.univ.sum (fun i => a i * x i) = b := by
  -- Scale the Bézout coefficients by the desired right-hand side.
  obtain ⟨u, hu⟩ := hbezout
  refine ⟨fun i ↦ u i * b, ?_⟩
  -- Associativity and distributivity turn the scaled sum into `1 * b`.
  calc
    Finset.univ.sum (fun i => a i * (u i * b)) =
        Finset.univ.sum (fun i => (a i * u i) * b) := by
      simp only [mul_assoc]
    _ = (Finset.univ.sum (fun i => a i * u i)) * b := by
      rw [Finset.sum_mul]
    _ = b := by rw [hu, one_mul]

/-- In positive dimension, if the integer coefficients `a` generate the unit ideal
in `ℤ`, then the hyperplane with normal `a` contains an integer point at every
integral level `b`. -/
theorem integer_points_on_coprime_hyperplane
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ)
    (hcoprime : (Ideal.span (Set.range a) : Ideal ℤ) = ⊤)
    (b : ℤ) :
    ∃ x : Fin n → ℤ, Finset.univ.sum (fun i => a i * x i) = b := by
  -- The positive dimension supplies an index.
  cases Fin.pos_iff_nonempty.mp hn
  -- Unit-ideal generation says in particular that `1` lies in the span.
  have hone : (1 : ℤ) ∈ Ideal.span (Set.range a) := by
    rw [hcoprime]
    exact Submodule.mem_top
  -- The finite span characterization supplies Bézout coefficients.
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  refine integer_points_on_hyperplane_of_bezout a ?_ b
  -- Commute the products to match the coefficient order of the companion theorem.
  refine ⟨u, ?_⟩
  simpa only [mul_comm] using hu
