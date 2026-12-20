/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Matrix.MulVecSpectrum
public import ReasLib.Analysis.RCLike.Metric

/-!
# Gershgorin bounds for Hermitian spectra

Each row of a square matrix over an `RCLike` field gives an interval centered
at the real part of its diagonal entry, with radius the sum of the norms of
its off-diagonal entries. The smallest lower endpoint and largest upper endpoint
bound every eigenvalue of a Hermitian matrix.

The same endpoints bound the infimum and supremum of the real spectrum, both
for the matrix and for its matrix-vector multiplication endomorphism.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 1.
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- Lower endpoint of the Gershgorin interval enclosure determined by the rows of a finite square
matrix over an `RCLike` field. -/
noncomputable def gershgorinLowerBound (A : Matrix n n 𝕜) : ℝ :=
  let _ : DecidableEq n := Classical.decEq n
  sInf (Set.range fun i : n ↦
    RCLike.re (A i i) - Finset.sum (Finset.univ.erase i) (fun j ↦ ‖A i j‖))

/-- Upper endpoint of the Gershgorin interval enclosure determined by the rows of a finite square
matrix over an `RCLike` field. -/
noncomputable def gershgorinUpperBound (A : Matrix n n 𝕜) : ℝ :=
  let _ : DecidableEq n := Classical.decEq n
  sSup (Set.range fun i : n ↦
    RCLike.re (A i i) + Finset.sum (Finset.univ.erase i) (fun j ↦ ‖A i j‖))

/-- The lower Gershgorin interval endpoint bounds every indexed Hermitian eigenvalue from below. -/
theorem gershgorinLowerBound_le_eigenvalue
    [DecidableEq n] (A : Matrix n n 𝕜) (hA : A.IsHermitian) (i : n) :
    gershgorinLowerBound A ≤ hA.eigenvalues i := by
  let rowLower : n → ℝ := fun k ↦
    RCLike.re (A k k) - Finset.sum (Finset.univ.erase k) (fun j ↦ ‖A k j‖)
  -- Move the real Hermitian eigenvalue into the ambient `𝕜`-spectrum so Gershgorin applies.
  have hEig : Module.End.HasEigenvalue A.toLin' (hA.eigenvalues i : 𝕜) := by
    have hMemMatrix : (hA.eigenvalues i : 𝕜) ∈ spectrum 𝕜 A := by
      exact (spectrum.algebraMap_mem_iff 𝕜).2 (hA.eigenvalues_mem_spectrum_real i)
    have hMemLin : (hA.eigenvalues i : 𝕜) ∈ spectrum 𝕜 A.toLin' := by
      rwa [spectrum_toLin']
    apply Module.End.HasEigenvalue.of_mem_spectrum
    exact hMemLin
  -- Gershgorin gives a witness row whose disk contains the eigenvalue.
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hEig
  have hkBounds := RCLike.bounds_of_real_mem_closedBall hk
  have hLowerRow : gershgorinLowerBound A ≤ rowLower k := by
    have hcsInf : sInf (Set.range rowLower) ≤ rowLower k :=
      csInf_le (Finite.bddBelow_range rowLower) ⟨k, rfl⟩
    have hDecEq : Classical.decEq n = ‹DecidableEq n› := Subsingleton.elim _ _
    unfold gershgorinLowerBound
    dsimp only
    rw [hDecEq]
    exact hcsInf
  -- The chosen row endpoint bounds the eigenvalue from below, so the global infimum does too.
  exact hLowerRow.trans hkBounds.1

/-- The lower Gershgorin interval endpoint bounds the infimum of the Hermitian eigenvalue range. -/
theorem gershgorinLowerBound_le_sInf_eigenvalues
    [DecidableEq n] (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    gershgorinLowerBound A ≤ sInf (Set.range hA.eigenvalues) := by
  rcases (Set.range hA.eigenvalues).eq_empty_or_nonempty with hEmpty | hNonempty
  · have hIndexEmpty : IsEmpty n := Set.range_eq_empty_iff.mp hEmpty
    have hRangeEmpty (f : n → ℝ) : Set.range f = ∅ := Set.range_eq_empty_iff.mpr hIndexEmpty
    -- Both ranges are empty, so their conditional sInf values agree.
    simp only [gershgorinLowerBound, hRangeEmpty, le_refl]
  · refine le_csInf hNonempty ?_
    intro x hx
    rcases hx with ⟨i, rfl⟩
    exact gershgorinLowerBound_le_eigenvalue A hA i

/-- The lower Gershgorin interval endpoint bounds the infimum of the real spectrum of a
Hermitian matrix. -/
theorem gershgorinLowerBound_le_sInf_spectrum_real
    [DecidableEq n] (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    gershgorinLowerBound A ≤ sInf (spectrum ℝ A) := by
  simpa [hA.spectrum_real_eq_range_eigenvalues] using
    gershgorinLowerBound_le_sInf_eigenvalues A hA

/-- The lower Gershgorin interval endpoint bounds the infimum of the real spectrum of the
multiplication endomorphism of a Hermitian matrix. -/
theorem gershgorinLowerBound_le_sInf_spectrum_mulVecLin
    (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    gershgorinLowerBound A ≤ sInf (spectrum ℝ A.mulVecLin) := by
  classical
  -- Transport the already-proved matrix-spectrum bound across the `mulVecLin` spectrum identity.
  simpa [spectrum_real_mulVecLin A] using
    (gershgorinLowerBound_le_sInf_spectrum_real A hA)

/-- The upper Gershgorin interval endpoint bounds every indexed Hermitian eigenvalue from above. -/
theorem eigenvalue_le_gershgorinUpperBound
    [DecidableEq n] (A : Matrix n n 𝕜) (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ gershgorinUpperBound A := by
  let rowUpper : n → ℝ := fun k ↦
    RCLike.re (A k k) + Finset.sum (Finset.univ.erase k) (fun j ↦ ‖A k j‖)
  -- Move the real Hermitian eigenvalue into the ambient `𝕜`-spectrum so Gershgorin applies.
  have hEig : Module.End.HasEigenvalue A.toLin' (hA.eigenvalues i : 𝕜) := by
    have hMemMatrix : (hA.eigenvalues i : 𝕜) ∈ spectrum 𝕜 A := by
      exact (spectrum.algebraMap_mem_iff 𝕜).2 (hA.eigenvalues_mem_spectrum_real i)
    have hMemLin : (hA.eigenvalues i : 𝕜) ∈ spectrum 𝕜 A.toLin' := by
      rwa [spectrum_toLin']
    apply Module.End.HasEigenvalue.of_mem_spectrum
    exact hMemLin
  -- Gershgorin gives a witness row whose disk contains the eigenvalue.
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hEig
  have hkBounds := RCLike.bounds_of_real_mem_closedBall hk
  have hUpperRow : rowUpper k ≤ gershgorinUpperBound A := by
    have hcsSup : rowUpper k ≤ sSup (Set.range rowUpper) :=
      le_csSup (Finite.bddAbove_range rowUpper) ⟨k, rfl⟩
    have hDecEq : Classical.decEq n = ‹DecidableEq n› := Subsingleton.elim _ _
    unfold gershgorinUpperBound
    dsimp only
    rw [hDecEq]
    exact hcsSup
  -- The chosen row endpoint bounds the eigenvalue from above, so the global supremum does too.
  exact hkBounds.2.trans hUpperRow

/-- The upper Gershgorin interval endpoint bounds the supremum of the Hermitian eigenvalue range. -/
theorem sSup_eigenvalues_le_gershgorinUpperBound
    [DecidableEq n] (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    sSup (Set.range hA.eigenvalues) ≤ gershgorinUpperBound A := by
  rcases (Set.range hA.eigenvalues).eq_empty_or_nonempty with hEmpty | hNonempty
  · have hIndexEmpty : IsEmpty n := Set.range_eq_empty_iff.mp hEmpty
    have hRangeEmpty (f : n → ℝ) : Set.range f = ∅ := Set.range_eq_empty_iff.mpr hIndexEmpty
    -- Both ranges are empty, so their conditional sSup values agree.
    simp only [gershgorinUpperBound, hRangeEmpty, le_refl]
  · refine csSup_le hNonempty ?_
    intro x hx
    rcases hx with ⟨i, rfl⟩
    exact eigenvalue_le_gershgorinUpperBound A hA i

/-- The upper Gershgorin interval endpoint bounds the supremum of the real spectrum of a
Hermitian matrix. -/
theorem sSup_spectrum_real_le_gershgorinUpperBound
    [DecidableEq n] (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    sSup (spectrum ℝ A) ≤ gershgorinUpperBound A := by
  simpa [hA.spectrum_real_eq_range_eigenvalues] using
    sSup_eigenvalues_le_gershgorinUpperBound A hA

/-- The upper Gershgorin interval endpoint bounds the supremum of the real spectrum of the
multiplication endomorphism of a Hermitian matrix. -/
theorem sSup_spectrum_mulVecLin_le_gershgorinUpperBound
    (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    sSup (spectrum ℝ A.mulVecLin) ≤ gershgorinUpperBound A := by
  classical
  -- Transport the already-proved matrix-spectrum bound across the `mulVecLin` spectrum identity.
  simpa [spectrum_real_mulVecLin A] using
    (sSup_spectrum_real_le_gershgorinUpperBound A hA)

end Matrix
