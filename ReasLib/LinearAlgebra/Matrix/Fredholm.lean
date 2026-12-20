/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The finite-dimensional Fredholm alternative

For a finite real matrix `A`, the system `A *ᵥ x = b` is unsolvable exactly
when a row vector annihilates `A` but pairs nontrivially with `b`. The witness
comes from a linear functional that vanishes on the range of `A` and is
represented by a dot product.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Section 1.5.
-/

open scoped Matrix

public section

namespace Matrix

private lemma existsDotProductRepresentation
    {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : (ι → R) →ₗ[R] R) :
    ∃ u : ι → R, ∀ x : ι → R, u ⬝ᵥ x = f x := by
  classical
  refine ⟨fun i ↦ f (fun j ↦ if i = j then 1 else 0), ?_⟩
  intro x
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [dotProduct, smul_eq_mul, mul_comm]

private lemma memRangeMulVecLin_iff
    {m n R : Type*} [Fintype n] [CommSemiring R]
    (A : Matrix m n R) (b : m → R) :
    b ∈ LinearMap.range A.mulVecLin ↔ ∃ x : n → R, A *ᵥ x = b := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : A *ᵥ x = b := by
      simpa only [Matrix.mulVecLin_apply] using hx
    exact ⟨x, hx'⟩
  · rintro ⟨x, hx⟩
    have hx' : A.mulVecLin x = b := by
      simpa only [Matrix.mulVecLin_apply] using hx
    exact ⟨x, hx'⟩

private lemma vecMulVanishesOfDotProductMulVecVanishes
    {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    (A : Matrix m n R) (u : m → R)
    (h : ∀ x : n → R, u ⬝ᵥ (A *ᵥ x) = 0) :
    u ᵥ* A = 0 := by
  apply dotProduct_eq_zero
  intro x
  rw [← Matrix.dotProduct_mulVec]
  exact h x

/-- For a real finite matrix, an infeasible right-hand side is separated from
the matrix range by a row vector annihilating the matrix. -/
theorem fredholmAlternative
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    (¬ ∃ x : Fin n → ℝ, A *ᵥ x = b) ↔
      ∃ u : Fin m → ℝ, u ᵥ* A = 0 ∧ u ⬝ᵥ b ≠ 0 := by
  constructor
  · intro hInfeasible
    have hbNotMem : b ∉ LinearMap.range A.mulVecLin := by
      intro hbMem
      exact hInfeasible ((memRangeMulVecLin_iff A b).mp hbMem)
    obtain ⟨f, hfb, hRangeKer⟩ := Submodule.exists_le_ker_of_notMem hbNotMem
    obtain ⟨u, hu⟩ := existsDotProductRepresentation f
    refine ⟨u, ?_, ?_⟩
    · apply vecMulVanishesOfDotProductMulVecVanishes A u
      intro x
      rw [hu]
      apply LinearMap.mem_ker.mp
      apply hRangeKer
      have hx : A *ᵥ x = A *ᵥ x := rfl
      exact (memRangeMulVecLin_iff A (A *ᵥ x)).mpr ⟨x, hx⟩
    · rwa [hu]
  · rintro ⟨u, huA, hub⟩ ⟨x, hx⟩
    apply hub
    have hzero : (u ᵥ* A) ⬝ᵥ x = 0 := by
      rw [huA, zero_dotProduct]
    calc
      u ⬝ᵥ b = u ⬝ᵥ (A *ᵥ x) := congrArg (fun y ↦ u ⬝ᵥ y) hx.symm
      _ = (u ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec u A x
      _ = 0 := hzero

end Matrix
