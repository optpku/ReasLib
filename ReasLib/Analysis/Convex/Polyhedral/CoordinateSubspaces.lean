/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Polyhedrality of coordinate subspaces

Every real submodule of a finite coordinate space is a polyhedral convex set.
The proof expresses the kernel of the quotient map by finitely many linear
equations, one for each coordinate of a basis of the quotient.
-/

public section

/-- A real coordinate subspace is polyhedral, as its quotient map vanishes exactly
on its carrier. -/
theorem Submodule.isPolyhedralConvexSet {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    IsPolyhedralConvexSet n (L : Set (Fin n → ℝ)) := by
  let m := Module.finrank ℝ ((Fin n → ℝ) ⧸ L)
  let b := Module.finBasis ℝ ((Fin n → ℝ) ⧸ L)
  let a (i : Fin m) := (dotProductEquiv ℝ (Fin n)).symm ((b.coord i).comp L.mkQ)
  have ha (x : Fin n → ℝ) (i : Fin m) : x ⬝ᵥ a i = b.repr (L.mkQ x) i := by
    change x ⬝ᵥ a i = ((b.coord i).comp L.mkQ) x
    rw [dotProduct_comm, ← dotProductEquiv_apply_apply]
    exact congrArg (fun g : Module.Dual ℝ (Fin n → ℝ) ↦ g x)
      ((dotProductEquiv ℝ (Fin n)).apply_symm_apply _)
  have hL : (L : Set (Fin n → ℝ)) =
      {x | (∀ i : Fin m, x ⬝ᵥ a i = 0) ∧ (∀ j : Fin 0, x ⬝ᵥ (0 : Fin n → ℝ) ≤ 0)} := by
    ext x
    simp only [Set.mem_ofPred_eq, ha]
    change x ∈ L ↔ _
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, b.ext_elem_iff]
    simp [m]
  rw [hL]
  exact polyhedralConvexSet_solutionSet_linearEq_and_inequalities n m 0 a
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
