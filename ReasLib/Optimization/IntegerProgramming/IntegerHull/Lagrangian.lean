/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.IntegerHull.Polyhedral
public import ReasLib.Optimization.IntegerProgramming.NonnegativePolyhedron
public import ReasLib.Optimization.IntegerProgramming.TotalUnimodularity
public import ReasLib.Optimization.LinearProgramming.PolyhedralLagrangian

/-!
# Lagrangian duality over integer hulls

Let the base set consist of the integer points of a nonnegative system
with integral data. Its convex hull admits a rational polyhedral
description. When that hull meets the additional constraints, the
Lagrangian dual value for relaxing those constraints equals the linear
objective supremum over the intersection.

This dual value lies between the integer-program value and the continuous
relaxation value. Total unimodularity gives equality with the linear
relaxation for the base system under its integral right-hand side.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.1.
-/

open scoped Matrix

public section

namespace IntegerHull

variable {m₁ n : ℕ}

/-- A base set has an integral nonnegative origin when it consists of all the integer points
of some system `A₂ x ≤ b₂`, `x ≥ 0` with integral data. -/
@[expose] def IsIntegralNonnegativeOrigin
    (Q : Set (Fin n → ℝ)) : Prop :=
  ∃ m₂ : ℕ, ∃ A₂ : Matrix (Fin m₂) (Fin n) ℤ, ∃ b₂ : Fin m₂ → ℤ,
    Q = IntegerHull.points (nonnegative_matrix_polyhedron A₂ b₂)

/-- The convex hull of the integer points of an integral nonnegative system admits a rational
matrix presentation. -/
theorem IsIntegralNonnegativeOrigin.convexHull_presentation
    {Q : Set (Fin n → ℝ)} (hQ : IsIntegralNonnegativeOrigin Q) :
    ∃ p : ℕ, ∃ C : Matrix (Fin p) (Fin n) ℚ, ∃ d : Fin p → ℚ,
      convexHull ℝ Q = rational_matrix_polyhedron C d := by
  rcases hQ with ⟨m₂, A₂, b₂, rfl⟩
  have hHull := is_rational_polyhedron_hull (nonnegative_matrix_polyhedron A₂ b₂)
    (nonnegative_matrix_polyhedron_is_rational A₂ b₂)
  rw [hull_eq_convexHull] at hHull
  exact is_rational_polyhedron_iff.mp hHull

/-- For the integer points `Q` of a nonnegative system with integral data, the Lagrangian dual
value equals the supremum over the convexified feasible region when that region is nonempty. -/
theorem lagrangianDualValue_eq_convexHullValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (hQ : IsIntegralNonnegativeOrigin Q)
    (hfeas : Set.Nonempty (LagrangianRelaxation.convexHullFeasibleSet A₁ b₁ Q)) :
    LagrangianRelaxation.dualValue A₁ b₁ c Q =
      integer_program_value A₁ b₁ c (convexHull ℝ Q) := by
  obtain ⟨p, C, d, hconv⟩ := hQ.convexHull_presentation
  have hPrimal :
      Set.Nonempty (lagrangian_integer_feasible_set A₁ b₁ (rational_matrix_polyhedron C d)) := by
    simpa only [LagrangianRelaxation.convexHullFeasibleSet, hconv] using hfeas
  calc
    LagrangianRelaxation.dualValue A₁ b₁ c Q =
        LinearProgramming.polyhedralLagrangianDualValue A₁ b₁ c
          (C.map (Rat.castHom ℝ)) (fun i ↦ (d i : ℝ)) := by
      simp only [LagrangianRelaxation.dualValue_eq_sInf,
        LinearProgramming.polyhedralLagrangianDualValue_eq_sInf,
        LagrangianRelaxation.relaxationValue_eq_convexHull A₁ b₁ c Q, hconv]
    _ = integer_program_value A₁ b₁ c (rational_matrix_polyhedron C d) :=
      LinearProgramming.polyhedralLagrangianDualValue_eq_integerProgramValue A₁ b₁ c
        (C.map (Rat.castHom ℝ)) (fun i ↦ (d i : ℝ)) (Or.inl hPrimal)
    _ = integer_program_value A₁ b₁ c (convexHull ℝ Q) := by rw [hconv]

/-- For the integer points of a nonnegative system with integral data, an attained maximum
of the objective over the convexified feasible region equals the Lagrangian dual value. -/
theorem isGreatest_lagrangianDualValue
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (hQ : IsIntegralNonnegativeOrigin Q)
    (hmax :
      IsGreatest
        ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          LagrangianRelaxation.convexHullFeasibleSet A₁ b₁ Q)
        (integer_program_value A₁ b₁ c (convexHull ℝ Q))) :
    IsGreatest
      ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
        LagrangianRelaxation.convexHullFeasibleSet A₁ b₁ Q)
      (LagrangianRelaxation.dualValue A₁ b₁ c Q) := by
  have hfeas : Set.Nonempty (LagrangianRelaxation.convexHullFeasibleSet A₁ b₁ Q) := by
    rcases hmax.1 with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  -- Transport the attained maximum value across the equality of extended-real values.
  simpa [lagrangianDualValue_eq_convexHullValue A₁ b₁ c Q hQ hfeas]
    using hmax

/-- For the integer points of `A₂ x ≤ b₂`, `x ≥ 0`, the extended-real value under
the additional constraints `A₁ x ≤ b₁` is bounded above by the Lagrangian dual value. -/
theorem integerValue_le_dualValue
    {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℤ)
    (b₂ : Fin m₂ → ℤ)
    (c : Fin n → ℝ) :
    integer_program_value A₁ b₁ c (points (nonnegative_matrix_polyhedron A₂ b₂)) ≤
      LagrangianRelaxation.dualValue A₁ b₁ c (points (nonnegative_matrix_polyhedron A₂ b₂)) :=
  (LagrangianRelaxation.integerProgramValue_mono A₁ b₁ c
    (subset_convexHull ℝ (points (nonnegative_matrix_polyhedron A₂ b₂)))).trans
      (LagrangianRelaxation.convexHullValue_le_dualValue A₁ b₁ c
        (points (nonnegative_matrix_polyhedron A₂ b₂)))

/-- If the convex hull of the integer points of `A₂ x ≤ b₂`, `x ≥ 0` meets the
constraints `A₁ x ≤ b₁`, their Lagrangian dual value is at most the continuous
linear programming value with the same constraints and objective. -/
theorem dualValue_le_linearRelaxationValue
    {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℤ)
    (b₂ : Fin m₂ → ℤ)
    (c : Fin n → ℝ)
    (hfeas : Set.Nonempty (LagrangianRelaxation.convexHullFeasibleSet A₁ b₁
      (points (nonnegative_matrix_polyhedron A₂ b₂)))) :
    LagrangianRelaxation.dualValue A₁ b₁ c (points (nonnegative_matrix_polyhedron A₂ b₂)) ≤
      integer_program_value A₁ b₁ c (nonnegative_matrix_polyhedron A₂ b₂) := by
  have hQ : IsIntegralNonnegativeOrigin (points (nonnegative_matrix_polyhedron A₂ b₂)) :=
    ⟨m₂, A₂, b₂, rfl⟩
  rw [lagrangianDualValue_eq_convexHullValue A₁ b₁ c _ hQ hfeas]
  exact LagrangianRelaxation.integerProgramValue_mono A₁ b₁ c
    (convexHull_points_subset_nonnegativePolyhedron A₂ b₂)

/-- If the convex hull of the integer points of `A₂ x ≤ b₂`, `x ≥ 0` meets the
constraints `A₁ x ≤ b₁`, the Lagrangian dual value lies between the integer-program
value and the continuous linear programming value for the objective `c`. -/
theorem integerValue_le_dualValue_le_linearRelaxationValue
    {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℤ)
    (b₂ : Fin m₂ → ℤ)
    (c : Fin n → ℝ)
    (hfeas : Set.Nonempty (LagrangianRelaxation.convexHullFeasibleSet A₁ b₁
      (points (nonnegative_matrix_polyhedron A₂ b₂)))) :
    integer_program_value A₁ b₁ c (points (nonnegative_matrix_polyhedron A₂ b₂)) ≤
        LagrangianRelaxation.dualValue A₁ b₁ c (points (nonnegative_matrix_polyhedron A₂ b₂)) ∧
      LagrangianRelaxation.dualValue A₁ b₁ c (points (nonnegative_matrix_polyhedron A₂ b₂)) ≤
        integer_program_value A₁ b₁ c (nonnegative_matrix_polyhedron A₂ b₂) :=
  ⟨integerValue_le_dualValue A₁ b₁ A₂ b₂ c,
    dualValue_le_linearRelaxationValue A₁ b₁ A₂ b₂ c hfeas⟩

/-- For a nonnegative system with a totally unimodular matrix and integral right-hand
side, the extended-real Lagrangian dual value on its integer points equals the linear
programming relaxation value on the full polyhedron for every real objective. -/
theorem lagrangianDualValue_eq_lpValue_of_totallyUnimodular
    {m n : ℕ}
    (A₂ : Matrix (Fin m) (Fin n) ℤ)
    (b₂ : Fin m → ℤ)
    (c : Fin n → ℝ)
    (hA₂ : A₂.IsTotallyUnimodular) :
    LagrangianRelaxation.dualValue (A₂.map (Int.castRingHom ℝ)) (fun i ↦ (b₂ i : ℝ)) c
        (IntegerHull.points (nonnegative_matrix_polyhedron A₂ b₂)) =
      integer_program_value (A₂.map (Int.castRingHom ℝ)) (fun i ↦ (b₂ i : ℝ)) c
        (nonnegative_matrix_polyhedron A₂ b₂) := by
  have hPoly :
      nonnegative_matrix_polyhedron A₂ b₂ =
        nonnegativePolyhedronLe (A₂.map (Int.castRingHom ℝ)) (fun i ↦ (b₂ i : ℝ)) := by
    ext x
    rw [nonnegative_matrix_polyhedron, mem_nonnegativePolyhedronLe_iff]
    rfl
  have hQ :
      convexHull ℝ (IntegerHull.points (nonnegative_matrix_polyhedron A₂ b₂)) =
        nonnegativePolyhedronLe (A₂.map (Int.castRingHom ℝ)) (fun i ↦ (b₂ i : ℝ)) := by
    calc
      convexHull ℝ (IntegerHull.points (nonnegative_matrix_polyhedron A₂ b₂)) =
          IntegerHull.hull (nonnegative_matrix_polyhedron A₂ b₂) := rfl
      _ = nonnegative_matrix_polyhedron A₂ b₂ :=
          hull_eq_of_totallyUnimodular A₂ b₂ hA₂
      _ = _ := hPoly
  simpa only [← hPoly] using
    LagrangianRelaxation.dualValue_eq_lpValue_of_convexHull_eq
      (IntegerHull.points (nonnegative_matrix_polyhedron A₂ b₂))
      (A₂.map (Int.castRingHom ℝ))
      (fun i ↦ (b₂ i : ℝ))
      c
      hQ

end IntegerHull
