/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Analysis.Convex.Polyhedral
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

variable {n : ℕ} in
/-- A nonempty equality section of `R ⊆ P` has strictly smaller affine dimension than `P`
if its row has nonzero dot product with a direction of the affine span of `P`. -/
public theorem polyhedronDim_face_set_lt_of_nonzero_direction
    (P R : Set (Fin n → ℝ))
    {c : Fin n → ℝ}
    {d : ℝ}
    (hR_subset : R ⊆ P)
    (hFace_nonempty : (face_set R c d).Nonempty)
    (hRow :
      ∃ y : Fin n → ℝ,
        y ∈ (affineSpan ℝ P).direction ∧ c ⬝ᵥ y ≠ 0) :
    polyhedronDim (face_set R c d) < polyhedronDim P := by
  rcases hFace_nonempty with ⟨xF, hxF⟩
  rcases hRow with ⟨y, hy_dir, hy_ne⟩
  have hFace_subset_P : face_set R c d ⊆ P := by
    intro x hx
    exact hR_subset (mem_face_set_iff.mp hx).1
  have hAff_le : affineSpan ℝ (face_set R c d) ≤ affineSpan ℝ P :=
    affineSpan_mono ℝ hFace_subset_P
  have hFace_hyper :
      face_set R c d ⊆ {x : Fin n → ℝ | c ⬝ᵥ x = d} := by
    intro x hx
    exact (mem_face_set_iff.mp hx).2
  have hAffFace_hyper :
      (affineSpan ℝ (face_set R c d) : Set (Fin n → ℝ)) ⊆
        {x : Fin n → ℝ | c ⬝ᵥ x = d} :=
    affineSpan_subset_hyperplane_of_subset hFace_hyper
  have hxF_aff : xF ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) :=
    subset_affineSpan ℝ P (hFace_subset_P hxF)
  have hxOut : y +ᵥ xF ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) :=
    AffineSubspace.vadd_mem_of_mem_direction hy_dir hxF_aff
  have hxOut_not : y +ᵥ xF ∉ (affineSpan ℝ (face_set R c d) : Set (Fin n → ℝ)) := by
    intro hxAffFace
    have hxEq : c ⬝ᵥ (y +ᵥ xF) = d := hAffFace_hyper hxAffFace
    have hxFaceEq : c ⬝ᵥ xF = d := (mem_face_set_iff.mp hxF).2
    have : c ⬝ᵥ y = 0 := by
      simpa [vadd_eq_add, dotProduct_add, hxFaceEq, add_comm, add_left_comm, add_assoc] using hxEq
    exact hy_ne this
  have hAff_ne : affineSpan ℝ (face_set R c d) ≠ affineSpan ℝ P := by
    intro hEq
    exact hxOut_not (hEq ▸ hxOut)
  have hAff_lt : affineSpan ℝ (face_set R c d) < affineSpan ℝ P :=
    lt_of_le_of_ne hAff_le hAff_ne
  have hAff_nonempty :
      ((affineSpan ℝ (face_set R c d) : AffineSubspace ℝ (Fin n → ℝ)) :
        Set (Fin n → ℝ)).Nonempty := by
    exact ⟨xF, subset_affineSpan ℝ (face_set R c d) hxF⟩
  have hDir_lt :
      (affineSpan ℝ (face_set R c d)).direction < (affineSpan ℝ P).direction :=
    AffineSubspace.direction_lt_of_nonempty
      (k := ℝ)
      (V := Fin n → ℝ)
      (P := Fin n → ℝ)
      (s₁ := affineSpan ℝ (face_set R c d))
      (s₂ := affineSpan ℝ P)
      hAff_lt
      hAff_nonempty
  simpa only [polyhedronDim] using Submodule.finrank_lt_finrank_of_lt hDir_lt
