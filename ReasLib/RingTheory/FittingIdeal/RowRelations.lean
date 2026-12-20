/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.RingTheory.FittingIdeal.Basic
import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Operations
import ReasLib.RingTheory.FittingIdeal.RowIdeal

/-! The row determinant formula for a zeroth presentation Fitting ideal. -/

open Matrix

variable {R : Type} [CommRing R] {n : ℕ}

/-- For a presentation on `n` generators, the maximal minors of the kernel
matrix generate exactly the ideal of determinants of matrices of relations. -/
theorem rowFittingIdeal_eq_presentationFittingIdeal
    {M : Type*} [AddCommGroup M] [Module R M] (π : (Fin n → R) →ₗ[R] M) :
    rowFittingIdeal (LinearMap.ker π) = presentationFittingIdeal R M 0 π := by
  classical
  let A : Matrix (Fin n) (LinearMap.ker π) R := fun i x ↦ x.1 i
  change _ = Matrix.minorIdeal n A
  rw [← Matrix.minorIdeal_transpose_eq]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨B, hB, rfl⟩
    convert Matrix.det_submatrix_mem_minorIdeal_of_rowMap n A.transpose
      (fun i ↦ ⟨B i, hB i⟩) (Function.Embedding.refl _) using 1
    congr!
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨f, e⟩, rfl⟩
    let B : Matrix (Fin n) (Fin n) R := fun i ↦ (f i).1
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective e
      (Finite.injective_iff_bijective.mp e.injective)
    dsimp only
    change (B.submatrix id σ).det ∈ rowFittingIdeal (LinearMap.ker π)
    rw [Matrix.det_permute']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨B, fun i ↦ (f i).2, by congr⟩)

/-- The quotient presentation recovers the row determinant ideal. -/
theorem rowFittingIdeal_eq_quotient_presentation (N : Submodule R (Fin n → R)) :
    rowFittingIdeal N = presentationFittingIdeal R _ 0 N.mkQ := by
  rw [← rowFittingIdeal_eq_presentationFittingIdeal, Submodule.ker_mkQ]

/-- The intrinsic infimum is bounded by the ideal of this particular presentation. -/
theorem fittingIdeal_quotient_le_rowFittingIdeal (N : Submodule R (Fin n → R)) :
    fittingIdeal R ((Fin n → R) ⧸ N) 0 ≤ rowFittingIdeal N := by
  rw [rowFittingIdeal_eq_quotient_presentation]
  exact sInf_le ⟨⟨n, N.mkQ, N.mkQ_surjective⟩, rfl⟩
