/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Affine maps with integer data

An integer matrix and translation vector define a real affine map by
casting their entries. Its coordinate formula in dimension two expands
to two matrix-entry products plus the translation. Evaluating on an
embedded integer vector gives the cast of the integer affine expression,
so the map preserves the embedded integer lattice.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

public section

open scoped Matrix

namespace AffineMap

/-- The real affine map given by an integer matrix and an integer translation vector,
with the entries cast to the reals. -/
@[expose] def ofIntegerMatrix {d : ℕ} (c : Fin d → ℤ) (M : Matrix (Fin d) (Fin d) ℤ) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  (Matrix.toLin' fun i j ↦ (M i j : ℝ)).toAffineMap +ᵥ
    AffineMap.const ℝ (Fin d → ℝ) (fun i ↦ (c i : ℝ))

/-- Applying the real affine map multiplies by the cast integer matrix and adds the cast
translation vector. -/
theorem ofIntegerMatrix_apply {d : ℕ} (c : Fin d → ℤ) (M : Matrix (Fin d) (Fin d) ℤ)
    (x : Fin d → ℝ) :
    ofIntegerMatrix c M x = (fun i j ↦ (M i j : ℝ)) *ᵥ x + (fun i ↦ (c i : ℝ)) := by
  simp [ofIntegerMatrix]
  exact Matrix.toLin'_apply _ x

/-- In two coordinates, each output is the sum of the two matrix-entry products and the
corresponding translation coordinate. -/
theorem ofIntegerMatrix_apply_finTwo
    (c : Fin 2 → ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → ℝ) :
    ofIntegerMatrix c M x =
      fun i ↦ (M i 0 : ℝ) * x 0 + (M i 1 : ℝ) * x 1 + (c i : ℝ) := by
  rw [ofIntegerMatrix_apply]
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Evaluating the real affine map at an embedded integer vector agrees with applying the
integer affine transformation and then casting the result to the reals. -/
theorem ofIntegerMatrix_apply_intCast {d : ℕ} (c : Fin d → ℤ) (M : Matrix (Fin d) (Fin d) ℤ)
    (z : Fin d → ℤ) :
    ofIntegerMatrix c M (Int.cast ∘ z) = Int.cast ∘ (M *ᵥ z + c) := by
  rw [ofIntegerMatrix_apply]
  funext i
  change ((M.map (Int.castRingHom ℝ) *ᵥ (Int.castRingHom ℝ ∘ z)) i) + (c i : ℝ) =
    (((M *ᵥ z) i + c i : ℤ) : ℝ)
  rw [← RingHom.map_mulVec, Int.cast_add]
  rfl

end AffineMap
