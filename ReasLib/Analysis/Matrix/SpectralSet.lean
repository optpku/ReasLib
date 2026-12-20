/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.FunctionSymmetry.Spectral
public import ReasLib.Analysis.Convex.ExtendedIndicator

/-!
# Symmetric spectral sets

A set of real symmetric matrices is symmetric spectral if its extended indicator
factors through the eigenvalue map as the extended indicator of an associated set of
vectors. The associated indicator is proper and permutation symmetric, so membership
is independent of the eigenvalue ordering. This factorization makes the matrix
indicator a symmetric spectral function.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- A set `C ⊆ ℝ^n` is associated to a set `T` of real symmetric matrices when its extended
indicator is proper and permutation symmetric, and the extended indicator of `T` is its
composition with the Hermitian eigenvalue-coordinate map `symmetricMatrices.eigenvalues`.
Properness is included in `IsPermutationSymmetricFunction`; permutation invariance makes the
choice of eigenvalue ordering immaterial. -/
def IsAssociatedSymmetricSpectralSet
    (T : Set (symmetricMatrices n)) (C : Set (Fin n → ℝ)) : Prop :=
  IsPermutationSymmetricFunction (extendedIndicator C) ∧
    extendedIndicator T = extendedIndicator C ∘ symmetricMatrices.eigenvalues

/-- A set of real symmetric matrices is symmetric spectral when its extended indicator is
the extended indicator of an associated set in `ℝ^n` composed with the Hermitian
eigenvalue-coordinate map. The associated indicator is proper and permutation symmetric. -/
def IsSymmetricSpectralSet (T : Set (symmetricMatrices n)) : Prop :=
  ∃ C : Set (Fin n → ℝ), IsAssociatedSymmetricSpectralSet T C

/-- A set of real symmetric matrices is symmetric spectral exactly when it admits an
associated set in eigenvalue coordinates. -/
theorem isSymmetricSpectralSet_iff_exists_associatedSet (T : Set (symmetricMatrices n)) :
    IsSymmetricSpectralSet T ↔
      ∃ C : Set (Fin n → ℝ), IsAssociatedSymmetricSpectralSet T C := by
  -- The theorem just unpacks the existential content of `IsSymmetricSpectralSet`.
  rfl

/-- An associated set provides a proper permutation-symmetric eigenvalue factorization of
the extended indicator of the symmetric-matrix set. -/
theorem associated_set_factorization_of_extendedIndicator
    {T : Set (symmetricMatrices n)} {C : Set (Fin n → ℝ)}
    (hTC : IsAssociatedSymmetricSpectralSet T C) :
    HasPermutationSymmetricEigenvalueFactorization (extendedIndicator T) := by
  rcases hTC with ⟨hC_perm, hcomp⟩
  -- Repackage the associated indicator and its properness into the factorization constructor.
  exact
    HasPermutationSymmetricEigenvalueFactorization.mk
      (extendedIndicator C)
      hC_perm.toIsProperExtendedRealFunction
      hC_perm
      hcomp

/-- The extended indicator of a symmetric spectral set is a symmetric spectral function
on the real symmetric matrix space. -/
theorem extendedIndicator_isSymmetricSpectralFunction_of_isSymmetricSpectralSet
    {T : Set (symmetricMatrices n)} (hT : IsSymmetricSpectralSet T) :
    IsSymmetricSpectralFunction (extendedIndicator T) := by
  rcases hT with ⟨C, hTC⟩
  -- The associated set supplies the factorization recorded by the spectral-function class.
  exact ⟨associated_set_factorization_of_extendedIndicator hTC⟩
