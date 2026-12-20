/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Insert

/-!
# Infima over fibers

For a map `u` and a complete-lattice-valued function `φ`, `fiberInfimum u φ q`
takes the infimum of the values of `φ` on the fiber over `q`. An empty fiber
gives the top element, and every value attained on a fiber is an upper bound
on its infimum.

The ADMM image reduction specializes this construction to extended-real
objectives on the fibers of a real matrix and its affine translates.
-/

@[expose] public section

open Set

/-- The infimum of the values of `φ` at points mapped to `q` by `u`.
The infimum of an empty fiber is the top element. -/
def fiberInfimum {X Y L : Type*} [CompleteLattice L]
    (u : X → Y) (φ : X → L) (q : Y) : L :=
  sInf (φ '' (u ⁻¹' {q}))

/-- The fiber infimum is the infimum of the set of objective values on the fiber. -/
theorem fiberInfimum_apply {X Y L : Type*} [CompleteLattice L]
    (u : X → Y) (φ : X → L) (q : Y) :
    fiberInfimum u φ q = sInf {r | ∃ x, u x = q ∧ r = φ x} := by
  unfold fiberInfimum
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, hr.symm⟩, fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, hr.symm⟩⟩

/-- The objective value of any point in the fiber bounds its infimum from above. -/
theorem fiberInfimum_le_of_eq {X Y L : Type*} [CompleteLattice L]
    (u : X → Y) (φ : X → L) {x : X} {q : Y} (hx : u x = q) :
    fiberInfimum u φ q ≤ φ x := by
  rw [fiberInfimum_apply]
  exact sInf_le ⟨x, hx, rfl⟩

namespace ADMM.ImageReduction

/-- The extended-real infimum of a function over a matrix fiber. -/
noncomputable def fiberInf {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) : EReal :=
  fiberInfimum L.mulVec φ q

/-- Evaluation of a fiber infimum by its defining set of attained values. -/
theorem fiberInf_apply {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) :
    fiberInf φ L q = sInf {r | ∃ x, L.mulVec x = q ∧ r = φ x} :=
  fiberInfimum_apply L.mulVec φ q

/-- A fiber infimum is bounded above by the value at every displayed point of
the fiber. -/
theorem fiberInf_le_of_mulVec_eq {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} {q : Fin m → ℝ}
    (hx : L.mulVec x = q) :
    fiberInf φ L q ≤ φ x :=
  fiberInfimum_le_of_eq L.mulVec φ hx

/-- The extended-real infimum of a function over the affine matrix fiber
`L.mulVec x - b = v`. -/
noncomputable def shiftedFiberInf {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (b v : Fin m → ℝ) : EReal :=
  fiberInfimum (fun x ↦ L.mulVec x - b) φ v

/-- Evaluation of an affine-fiber infimum by its defining set of attained values. -/
theorem shiftedFiberInf_apply {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (b v : Fin m → ℝ) :
    shiftedFiberInf φ L b v =
      sInf {r | ∃ x, L.mulVec x - b = v ∧ r = φ x} :=
  fiberInfimum_apply (fun x ↦ L.mulVec x - b) φ v

/-- The affine fiber construction with zero shift is the ordinary matrix
fiber construction. -/
lemma shiftedFiberInf_zero {n m : ℕ} (φ : (Fin n → ℝ) → EReal)
    (L : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) :
    shiftedFiberInf φ L 0 q = fiberInf φ L q := by
  rw [shiftedFiberInf_apply, fiberInf_apply]
  congr 1
  ext r
  simp only [mem_ofPred_eq, sub_zero]

end ADMM.ImageReduction
