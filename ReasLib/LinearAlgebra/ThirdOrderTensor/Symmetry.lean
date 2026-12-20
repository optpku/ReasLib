/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.ThirdOrderTensor
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetry of third-order tensors

A symmetric third-order tensor is invariant under all permutations of its three
coordinate slots. Invariance under the two adjacent swaps suffices because they
generate the permutation group.

For a symmetric tensor, the two vector arguments of `mulVecVec` can be interchanged.
Pairing its output with a third vector by the dot product gives a scalar that is
also invariant under swapping that vector with the first contraction argument.
-/

public section

open scoped BigOperators

namespace ThirdOrderTensor

variable {n : ℕ}

/-- A symmetric third-order tensor is invariant under permuting its three coordinate indices. -/
@[expose] def IsSymmetric (T : ThirdOrderTensor n) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3 → Fin n,
    T (i (σ 0)) (i (σ 1)) (i (σ 2)) = T (i 0) (i 1) (i 2)

/-- The two adjacent coordinate symmetries imply invariance under each generator
`Equiv.swap t.castSucc t.succ` of `Perm (Fin 3)`. -/
private lemma adjacentSwapInvariant
    (T : ThirdOrderTensor n)
    (h01 : ∀ i j k, T i j k = T j i k)
    (h12 : ∀ i j k, T i j k = T i k j)
    (t : Fin 2) (idx : Fin 3 → Fin n) :
    T (idx ((Equiv.swap t.castSucc t.succ) 0))
      (idx ((Equiv.swap t.castSucc t.succ) 1))
      (idx ((Equiv.swap t.castSucc t.succ) 2)) =
      T (idx 0) (idx 1) (idx 2) := by
  -- Each generator is one of the two adjacent swaps, so `fin_cases` reduces to the
  -- corresponding hypothesis immediately.
  fin_cases t
  · simpa [Equiv.swap_apply_def] using (h01 (idx 0) (idx 1) (idx 2)).symm
  · simpa [Equiv.swap_apply_def] using (h12 (idx 0) (idx 1) (idx 2)).symm

/-- Invariance under each of two slot permutations implies invariance under their product. -/
private lemma permInvariantMul
    (T : ThirdOrderTensor n)
    {σ τ : Equiv.Perm (Fin 3)}
    (hσ : ∀ idx : Fin 3 → Fin n,
      T (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) = T (idx 0) (idx 1) (idx 2))
    (hτ : ∀ idx : Fin 3 → Fin n,
      T (idx (τ 0)) (idx (τ 1)) (idx (τ 2)) = T (idx 0) (idx 1) (idx 2)) :
    ∀ idx : Fin 3 → Fin n,
      T (idx ((σ * τ) 0)) (idx ((σ * τ) 1)) (idx ((σ * τ) 2)) =
        T (idx 0) (idx 1) (idx 2) := by
  intro idx
  -- Apply invariance under the right factor to the reindexed coordinates, then under the left.
  calc
    T (idx ((σ * τ) 0)) (idx ((σ * τ) 1)) (idx ((σ * τ) 2))
        = T ((idx ∘ σ) (τ 0)) ((idx ∘ σ) (τ 1)) ((idx ∘ σ) (τ 2)) := by
            simp [Equiv.Perm.mul_apply, Function.comp_apply]
    _ = T ((idx ∘ σ) 0) ((idx ∘ σ) 1) ((idx ∘ σ) 2) := hτ (idx ∘ σ)
    _ = T (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) := rfl
    _ = T (idx 0) (idx 1) (idx 2) := hσ idx

/-- The two adjacent transpositions generate all permutations of the three tensor slots. -/
private lemma isSymmetricOfAdjacentTranspositions
    (T : ThirdOrderTensor n)
    (h01 : ∀ i j k, T i j k = T j i k)
    (h12 : ∀ i j k, T i j k = T i k j) :
    T.IsSymmetric := by
  intro σ idx
  have hgen :
      σ ∈ Submonoid.closure (Set.range fun t : Fin 2 ↦ Equiv.swap t.castSucc t.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ 2]
    simp
  exact Submonoid.closure_induction
    (s := Set.range fun t : Fin 2 ↦ Equiv.swap t.castSucc t.succ)
    (motive := fun τ _ ↦ ∀ idx : Fin 3 → Fin n,
      T (idx (τ 0)) (idx (τ 1)) (idx (τ 2)) = T (idx 0) (idx 1) (idx 2))
    (fun τ hτ idx ↦ by
      rcases hτ with ⟨t, rfl⟩
      exact adjacentSwapInvariant T h01 h12 t idx)
    (by intro idx; rfl)
    (fun τ υ _ _ hτinv hυinv idx ↦ permInvariantMul T hτinv hυinv idx)
    hgen idx

/-- Symmetry can be checked on the adjacent transpositions generating `Perm (Fin 3)`. -/
theorem isSymmetric_iff_adjacent_transpositions
    (T : ThirdOrderTensor n) :
    T.IsSymmetric ↔
      (∀ i j k, T i j k = T j i k) ∧
        ∀ i j k, T i j k = T i k j := by
  constructor
  · intro hsymm
    -- Read off the two adjacent swaps directly from the full permutation invariance.
    refine ⟨?_, ?_⟩
    · intro i j k
      simpa [Equiv.swap_apply_def] using (hsymm (Equiv.swap 0 1) ![i, j, k]).symm
    · intro i j k
      simpa [Equiv.swap_apply_def] using (hsymm (Equiv.swap 1 2) ![i, j, k]).symm
  · intro h
    -- The adjacent swaps generate `Perm (Fin 3)`, so the closure argument applies.
    rcases h with ⟨h01, h12⟩
    exact isSymmetricOfAdjacentTranspositions T h01 h12

/-- Symmetry lets the last two contraction arguments of
`mulVecVec` commute. -/
lemma IsSymmetric.mulVecVec_comm
    {T : ThirdOrderTensor n} (hT : T.IsSymmetric) (v w : EuclideanSpace ℝ (Fin n)) :
    T.mulVecVec v w = T.mulVecVec w v := by
  rcases (isSymmetric_iff_adjacent_transpositions T).1 hT with ⟨_, h12⟩
  -- Swap the last two tensor slots coordinatewise and regroup the resulting finite sums.
  ext i
  rw [ThirdOrderTensor.mulVecVec_apply_eq_sum, ThirdOrderTensor.mulVecVec_apply_eq_sum]
  calc
    ∑ j, ∑ k, T i j k * v.ofLp j * w.ofLp k
        = ∑ j, ∑ k, T i k j * v.ofLp j * w.ofLp k := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [h12]
    _ = ∑ j, ∑ k, T i k j * w.ofLp k * v.ofLp j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          refine Finset.sum_congr rfl ?_
          intro k hk
          ring
    _ = ∑ j, ∑ k, T i j k * w.ofLp j * v.ofLp k := by
          rw [Finset.sum_comm]

/-- Symmetry in the first two tensor slots swaps the vector
paired against `mulVecVec`. -/
lemma IsSymmetric.dot_mulVecVec_eq
    {T : ThirdOrderTensor n} (hT : T.IsSymmetric) (u v w : EuclideanSpace ℝ (Fin n)) :
    dotProduct u (T.mulVecVec v w) = dotProduct v (T.mulVecVec u w) :=
  by
  rcases (isSymmetric_iff_adjacent_transpositions T).1 hT with ⟨h01, _⟩
  -- Rewrite both dot products as triple coordinate sums, then swap the first two tensor slots
  -- using symmetry.
  have hsum :
      ∑ x, u x * (∑ y, ∑ z, T x y z * (v y * w z)) =
        ∑ y, v y * (∑ x, ∑ z, T y x z * (u x * w z)) := by
    calc
      ∑ x, u x * (∑ y, ∑ z, T x y z * (v y * w z))
          = ∑ x, ∑ y, ∑ z, T x y z * (u x * (v y * w z)) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              calc
                u x * (∑ y, ∑ z, T x y z * (v y * w z))
                    = ∑ y, ∑ z, u x * (T x y z * (v y * w z)) := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl ?_
                        intro y hy
                        rw [Finset.mul_sum]
                _ = ∑ y, ∑ z, T x y z * (u x * (v y * w z)) := by
                        refine Finset.sum_congr rfl ?_
                        intro y hy
                        refine Finset.sum_congr rfl ?_
                        intro z hz
                        ring
      _ = ∑ y, ∑ x, ∑ z, T y x z * (v y * (u x * w z)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro y hy
            refine Finset.sum_congr rfl ?_
            intro x hx
            refine Finset.sum_congr rfl ?_
            intro z hz
            rw [h01]
            ring
      _ = ∑ y, v y * (∑ x, ∑ z, T y x z * (u x * w z)) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            calc
              ∑ x, ∑ z, T y x z * (v y * (u x * w z))
                  = ∑ x, ∑ z, v y * (T y x z * (u x * w z)) := by
                      refine Finset.sum_congr rfl ?_
                      intro x hx
                      refine Finset.sum_congr rfl ?_
                      intro z hz
                      ring
              _ = v y * (∑ x, ∑ z, T y x z * (u x * w z)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl ?_
                    intro x hx
                    rw [Finset.mul_sum]
  simpa [dotProduct, ThirdOrderTensor.mulVecVec_apply_eq_sum, mul_assoc] using hsum

end ThirdOrderTensor
