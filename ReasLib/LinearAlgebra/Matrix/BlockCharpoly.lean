/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/LinearAlgebra/Matrix/Charpoly/Basic.lean
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import ReasLib.Data.Matrix.BlockDiagonal
import ReasLib.Tactic.StacksAttribute

/-! # Characteristic polynomials -/

add_to_stacks 00DX Matrix.aeval_self_charpoly

@[expose] public section

/-- The characteristic polynomial of a block diagonal matrix is the product of the
characteristic polynomials of its blocks. -/
@[simp] theorem Matrix.charpoly_blockDiagonal
    {m o R : Type*} [Fintype o] [DecidableEq o] [Fintype m] [DecidableEq m]
    [CommRing R] (M : o → Matrix m m R) :
    (blockDiagonal M).charpoly = ∏ i : o, (M i).charpoly := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT o
  obtain _ | _ := isEmpty_or_nonempty m
  · simp
  simp [(blockTriangular_blockDiagonal _).charpoly,
    Finset.image_univ_of_surjective Prod.snd_surjective, -reindex_apply, charpoly_reindex]
