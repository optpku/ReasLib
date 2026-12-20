/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Pengfei Hao, Zaiwen Wen
-/

public import ReasLib.Analysis.AffineSpace.Basic
import ReasLib.LinearAlgebra.AffineSolutionSet

/-!
# Affine sets as solutions of matrix equations

The solutions of a finite real matrix equation form an affine set, and every
affine subset of a finite-dimensional real coordinate space is the solution
set of such an equation. The module identifies the solution set with the
intersection of the individual row solution sets and treats the two cases
of a zero row according to whether its right-hand side is zero.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 1.
-/

open scoped Matrix

public section

/-- The solution set of a real matrix equation is affine, and every affine subset of
`ℝⁿ` is the solution set of a finite real matrix system. -/
theorem affineSet_iff_eq_mulVec (m n : Nat) (b : Fin m → Real)
    (B : Matrix (Fin m) (Fin n) Real) :
    IsAffineSet n {x : Fin n → Real | B.mulVec x = b} ∧
      (∀ M : Set (Fin n → Real), IsAffineSet n M →
        ∃ m' : Nat, ∃ b' : Fin m' → Real,
          ∃ B' : Matrix (Fin m') (Fin n) Real,
            M = {x : Fin n → Real | B'.mulVec x = b'}) := by
  refine ⟨isAffineSet_mulVec_eq m n b B, ?_⟩
  intro M hM
  have hspan : (affineSpan Real M : Set (Fin n → Real)) = M :=
    (eq_affineSpan_iff_exists_affineSubspace (k := Real) M).2
      ((isAffineSet_iff_affineSubspace n M).1 hM)
  obtain ⟨m', B', b', hM'⟩ :=
    (eq_affineSpan_iff_exists_matrix_eq_solution_set (K := Real) M).1 hspan
  exact ⟨m', b', B', hM'⟩

namespace ReasLib

open Classical in
/-- A matrix fiber is the intersection of its row equation sets. -/
lemma mulVec_fiber_eq_sInter_rows (m n : Nat) (B : Matrix (Fin m) (Fin n) Real)
    (b : Fin m → Real) :
    {x : Fin n → Real | B.mulVec x = b} =
      ⋂₀ ((Finset.univ.image
        (fun i : Fin m => {x : Fin n → Real | (B i) ⬝ᵥ x = b i})) :
        Set (Set (Fin n → Real))) := by
  classical
  ext x
  constructor
  · intro hx
    refine (Set.mem_sInter).2 ?_
    intro H hH
    have hH' : H ∈ (Finset.univ.image
        (fun i : Fin m => {x : Fin n → Real | (B i) ⬝ᵥ x = b i})) := hH
    rcases Finset.mem_image.1 hH' with ⟨i, _, rfl⟩
    have hx' : B.mulVec x = b := by
      simpa using hx
    have hx_i : (B i) ⬝ᵥ x = b i := by
      have h := congrArg (fun f => f i) hx'
      simpa [Matrix.mulVec] using h
    simpa using hx_i
  · intro hx
    apply funext
    intro i
    have hmem :
        {x : Fin n → Real | (B i) ⬝ᵥ x = b i} ∈
          (Finset.univ.image
            (fun i : Fin m => {x : Fin n → Real | (B i) ⬝ᵥ x = b i})) := by
      refine Finset.mem_image.2 ?_
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have hx_i : x ∈ {x : Fin n → Real | (B i) ⬝ᵥ x = b i} :=
      (Set.mem_sInter).1 hx _ hmem
    have hx_eq : (B i) ⬝ᵥ x = b i := by
      simpa using hx_i
    simpa [Matrix.mulVec] using hx_eq

/-- The equation for a zero row is either `univ` or `empty`. -/
lemma zero_dotProduct_fiber (n : Nat) (β : Real) :
    {x : Fin n → Real | (0 : Fin n → Real) ⬝ᵥ x = β} =
      (if β = 0 then Set.univ else (∅ : Set (Fin n → Real))) := by
  ext x
  by_cases hβ : β = 0
  · simp [hβ]
  · simp [hβ, eq_comm]

end ReasLib

end
