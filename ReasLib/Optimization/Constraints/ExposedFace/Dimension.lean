/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Affine dimension of equality sections

A section by a hyperplane with nonzero normal has codimension one in
`ℝ^(n+1)` when it contains `n+1` affinely independent points. A nonempty
equality section of a subset of `P` has strictly smaller affine dimension
than `P` if the normal pairs nontrivially with a direction of the affine
span of `P`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.2.
-/

open scoped Matrix

/-- An equality section of a set in `ℝ^(n+1)` has codimension one if its normal is
nonzero and the section contains `n+1` affinely independent points. -/
public theorem finrank_direction_face_set_add_one_of_affineIndependent
    {n : ℕ} {P : Set (Fin (n + 1) → ℝ)} {c : Fin (n + 1) → ℝ} {δ : ℝ}
    {p : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hc : c ≠ 0) (hp_range : Set.range p ⊆ face_set P c δ)
    (hp_aff : AffineIndependent ℝ p) :
    Module.finrank ℝ (affineSpan ℝ (face_set P c δ)).direction + 1 = n + 1 := by
  let L : Module.Dual ℝ (Fin (n + 1) → ℝ) := dotProductBilin ℝ ℝ c
  have hL : L ≠ 0 := by
    intro hzero
    apply hc
    funext j
    have hj := congrArg (fun f : Module.Dual ℝ (Fin (n + 1) → ℝ) ↦
      f (Pi.single j (1 : ℝ))) hzero
    simpa [L, dotProductBilin_apply_apply] using hj
  have hdir : (affineSpan ℝ (face_set P c δ)).direction ≤ LinearMap.ker L := by
    apply L.affineSpan_direction_le_ker_of_eq_on (b := δ)
    intro x hx
    simpa only [L, dotProductBilin_apply_apply] using (mem_face_set_iff.mp hx).2
  have hker : Module.finrank ℝ (LinearMap.ker L) + 1 = n + 1 := by
    simpa [Module.finrank_fintype_fun_eq_card] using L.finrank_ker_add_one_of_ne_zero hL
  have hlower : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤
      Module.finrank ℝ (affineSpan ℝ (face_set P c δ)).direction := by
    rw [direction_affineSpan]
    exact Submodule.finrank_mono (vectorSpan_mono ℝ hp_range)
  have hindependent : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 = n + 1 := by
    simpa using (AffineIndependent.finrank_vectorSpan_add_one (k := ℝ) (p := p) hp_aff)
  have hupper := Submodule.finrank_mono hdir
  omega
