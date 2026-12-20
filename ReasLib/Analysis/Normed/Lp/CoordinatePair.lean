/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pairing finite coordinate families in ℓ²

Two real coordinate families `(x, y)` are continuously linearly equivalent
to the finite exponent-two `lp` space of real pairs via the map
`i ↦ (y i, x i)`. The inverse recovers the two families from the second and
first components of each pair, respectively.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 9.
-/

public section

namespace lp

/-- Pairing two real coordinate families in swapped order gives a linear equivalence.
Its inverse reads the second and first projections of each pair. -/
private noncomputable def swappedCoordinatePairLinearEquiv (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) ≃ₗ[ℝ] (Fin N → ℝ × ℝ) where
  toFun := fun p i ↦ (p.2 i, p.1 i)
  invFun := fun z ↦ (fun i ↦ (z i).2, fun i ↦ (z i).1)
  left_inv := by
    -- Reading back the second and first coordinates recovers the original pair of families.
    intro p
    ext i <;> rfl
  right_inv := by
    -- Pairing the recovered coordinates returns the original family of pairs.
    intro z
    ext i <;> rfl
  map_add' := by
    -- The coordinatewise pairing map is additive in each family.
    intro p q
    ext i <;> rfl
  map_smul' := by
    -- Scalar multiplication also acts coordinatewise on the paired family.
    intro a p
    ext i <;> rfl

/-- The continuous linear equivalence that sends two real coordinate families `(x, y)`
to the family of swapped pairs `i ↦ (y i, x i)` in the finite `lp` space with exponent two. -/
noncomputable def swappedCoordinatePairEquiv (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) ≃L[ℝ] lp (fun _ : Fin N ↦ ℝ × ℝ) 2 :=
  (swappedCoordinatePairLinearEquiv N).toContinuousLinearEquiv.trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ × ℝ)).symm.trans
      ((lpPiLpₗᵢ (fun _ : Fin N ↦ ℝ × ℝ) ℝ).symm.toContinuousLinearEquiv))

/-- Evaluating the swapped-coordinate equivalence reads the second family first. -/
@[simp] theorem swappedCoordinatePairEquiv_apply (N : ℕ)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    swappedCoordinatePairEquiv N p i = (p.2 i, p.1 i) := by
  rfl

end lp
