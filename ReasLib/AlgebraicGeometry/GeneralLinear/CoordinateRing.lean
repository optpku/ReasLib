/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.LinearAlgebra.Matrix.GeneralLinearGroup
import Mathlib.Tactic.CrossRefAttribute

/-!
# The coordinate ring of the general linear group

This file owns the determinant localization representing invertible matrices indexed by an
arbitrary finite type. Rank-indexed APIs should specialize this owner to `Fin n`.
-/

@[expose] public section

noncomputable section

universe u v w

namespace AlgebraicGeometry.GeneralLinear

/-- The polynomial ring on the entries of an `ι × ι` matrix over `R`. -/
@[stacks 01KX "general-linear polynomial coordinate ring"]
abbrev polynomialRing (R : Type u) [CommRing R] (ι : Type w) :=
  MvPolynomial (ι × ι) R

/-- The generic `ι × ι` matrix over its polynomial coordinate ring. -/
@[stacks 01KX "generic matrix"]
noncomputable abbrev genericMatrix (R : Type u) [CommRing R] (ι : Type w) :
    Matrix ι ι (polynomialRing R ι) :=
  Matrix.mvPolynomialX ι ι R

/-- The coordinate in row `i` and column `j` of the generic matrix. -/
@[stacks 01KX "generic matrix coordinate"]
abbrev coordinate (R : Type u) [CommRing R] (ι : Type w) (i j : ι) :
    polynomialRing R ι :=
  MvPolynomial.X (i, j)

/-- The entries of the generic matrix are its polynomial coordinates. -/
@[simp]
abbrev genericMatrix_apply (R : Type u) [CommRing R] (ι : Type w) (i j : ι) :
    genericMatrix R ι i j = coordinate R ι i j :=
  Matrix.mvPolynomialX_apply ι ι R i j

/-- The determinant of the generic matrix. -/
@[stacks 01KX "generic matrix determinant"]
noncomputable abbrev determinant (R : Type u) [CommRing R] (ι : Type w)
    [Fintype ι] [DecidableEq ι] : polynomialRing R ι :=
  Matrix.det (genericMatrix R ι)

/-- The affine coordinate ring `R[xᵢⱼ, 1 / det(xᵢⱼ)]` representing invertible `ι × ι`
matrices. -/
@[stacks 01KX "general linear coordinate ring"]
noncomputable abbrev coordinateRing (R : Type u) [CommRing R] (ι : Type w)
    [Fintype ι] [DecidableEq ι] :=
  Localization.Away (determinant R ι)

/-- A generic matrix coordinate after localizing at the determinant. -/
@[stacks 01KX "localized generic matrix coordinate"]
noncomputable abbrev localizedCoordinate (R : Type u) [CommRing R] (ι : Type w)
    [Fintype ι] [DecidableEq ι] (i j : ι) : coordinateRing R ι :=
  algebraMap (polynomialRing R ι) (coordinateRing R ι) (coordinate R ι i j)

/-- The generic matrix after localizing all its entries at the determinant. -/
@[stacks 01KX "localized generic matrix"]
noncomputable abbrev localizedGenericMatrix (R : Type u) [CommRing R] (ι : Type w)
    [Fintype ι] [DecidableEq ι] : Matrix ι ι (coordinateRing R ι) :=
  (genericMatrix R ι).map (algebraMap (polynomialRing R ι) (coordinateRing R ι))

/-- The canonical inverse of the localized generic determinant. -/
@[stacks 01KX "inverse generic determinant"]
noncomputable abbrev localizedDeterminantInverse (R : Type u) [CommRing R] (ι : Type w)
    [Fintype ι] [DecidableEq ι] : coordinateRing R ι :=
  IsLocalization.Away.invSelf (determinant R ι)

/-- The localized generic determinant multiplied by its canonical inverse is one. -/
@[simp, stacks 01KX "inverse generic determinant law"]
abbrev localizedDeterminant_mul_inverse (R : Type u) [CommRing R] (ι : Type w)
    [Fintype ι] [DecidableEq ι] :
    algebraMap (polynomialRing R ι) (coordinateRing R ι) (determinant R ι) *
      localizedDeterminantInverse R ι = 1 :=
  IsLocalization.Away.mul_invSelf (determinant R ι)

/-- The canonical nonsingular inverse of the localized generic matrix. -/
@[stacks 01KX "inverse localized generic matrix"]
noncomputable abbrev localizedGenericMatrixInverse (R : Type u) [CommRing R] (ι : Type w)
    [Fintype ι] [DecidableEq ι] : Matrix ι ι (coordinateRing R ι) :=
  (localizedGenericMatrix R ι)⁻¹

/-- Evaluate the polynomial matrix-coordinate ring along a base map and an invertible matrix. -/
@[stacks 01KX "polynomial matrix evaluation"]
def matrixEval {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    (ι : Type w) [Fintype ι] [DecidableEq ι]
    (φ : R →+* A) (M : Matrix.GeneralLinearGroup ι A) : polynomialRing R ι →+* A :=
  MvPolynomial.eval₂Hom φ (fun ij ↦ M ij.1 ij.2)

namespace CoordinateRing

end CoordinateRing

end AlgebraicGeometry.GeneralLinear
