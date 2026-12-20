/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal matrices acting on Euclidean space

Multiplication by a real orthogonal matrix preserves the Euclidean norm. Given
a distinguished coordinate, every Euclidean vector is the image of the vector
whose distinguished coordinate is its norm and whose other coordinates are
zero. Thus the orthogonal group acts transitively on each sphere centered at
the origin.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

universe u

namespace Matrix.orthogonalGroup

open WithLp

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- An orthogonal matrix preserves the Euclidean norm of its coordinate vector. -/
lemma norm_toLp_smul (A : Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ) :
    ‖toLp 2 (A • x)‖ = ‖toLp 2 x‖ := by
  -- Compare squared norms and rewrite them as dot products of the coordinate vectors.
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, (A • x) i ^ 2 = dotProduct (A • x) (A • x) := by
      unfold dotProduct
      simp [sq]
    _ = dotProduct x x := by
      -- Orthogonality gives `Aᵀ * A = 1`, so the quadratic form is unchanged.
      change dotProduct (((A : Matrix ι ι ℝ).mulVec x)) (((A : Matrix ι ι ℝ).mulVec x)) =
        dotProduct x x
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 A.2, Matrix.vecMul_one]
    _ = ∑ i, x i ^ 2 := by
      unfold dotProduct
      simp [sq]

/-- Every Euclidean vector is the orthogonal image of a one-coordinate representative whose
distinguished coordinate is the norm of the vector. -/
lemma exists_smul_single_norm (i0 : ι) (x : EuclideanSpace ℝ ι) :
    ∃ A : Matrix.orthogonalGroup ι ℝ, toLp 2 (A • (Pi.single i0 ‖x‖ : ι → ℝ)) = x := by
  classical
  by_cases hx : x = 0
  · -- The zero vector is already the image of the zero radius under the identity matrix.
    refine ⟨1, ?_⟩
    simp [hx]
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let v : ι → EuclideanSpace ℝ ι := fun _ ↦ ‖x‖⁻¹ • x
    have hv : Orthonormal ℝ (({i0} : Set ι).domRestrict v) := by
      refine ⟨?_, ?_⟩
      · -- The distinguished vector is normalized to have norm `1`.
        intro i
        rcases i with ⟨i, hi⟩
        simp only [Set.mem_singleton_iff] at hi
        subst i
        change ‖v i0‖ = 1
        dsimp [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        field_simp [hnorm]
      · -- A singleton family is automatically pairwise orthogonal.
        intro i j hij
        rcases i with ⟨i, hi⟩
        rcases j with ⟨j, hj⟩
        simp only [Set.mem_singleton_iff] at hi hj
        subst i
        subst j
        exact (hij rfl).elim
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι :=
      finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
    let A : Matrix.orthogonalGroup ι ℝ :=
      ⟨(EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix b.toBasis,
        (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_mem_orthogonal b⟩
    refine ⟨A, ?_⟩
    ext i
    have hb_i0 : b i0 = ‖x‖⁻¹ • x := hb i0 (by simp)
    -- Expand the distinguished column of the orthogonal matrix and simplify the scaling.
    change (((A : Matrix ι ι ℝ).mulVec (Pi.single i0 ‖x‖ : ι → ℝ)) i) = x i
    simp [A, Matrix.mulVec_single, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr,
      hb_i0]
    field_simp [hnorm]

end Matrix.orthogonalGroup
