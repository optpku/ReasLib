/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.GeneralLinear.CoordinateRing
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
import Mathlib.Tactic.CrossRefAttribute

/-!
# The general linear scheme

The general linear scheme is the determinant basic open in matrix affine space. This file also
records its functor-of-points equivalence over `Spec(R)` and proposition-valued consequences.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped PrimeSpectrum

noncomputable section

universe u

namespace AlgebraicGeometry.GeneralLinear

/-- The affine space of all `ι × ι` matrices over `R`. -/
@[stacks 01KX "matrix affine space"]
abbrev matrixSpace (R : Type u) [CommRing R] (ι : Type u) : Scheme.{u} :=
  Spec (CommRingCat.of (polynomialRing R ι))

/-- The affine scheme representing invertible `ι × ι` matrices over `R`. -/
@[stacks 01KX "general linear scheme"]
noncomputable abbrev scheme (R : Type u) [CommRing R] (ι : Type u)
    [Fintype ι] [DecidableEq ι] : Scheme.{u} :=
  Spec (CommRingCat.of (coordinateRing R ι))

/-- The determinant basic open in matrix affine space. -/
@[stacks 01KX "invertible matrix locus"]
abbrev matrixSpaceOpen (R : Type u) [CommRing R] (ι : Type u)
    [Fintype ι] [DecidableEq ι] : (matrixSpace R ι).Opens :=
  D(determinant R ι)

/-- The determinant basic open is canonically isomorphic to the localization-spectrum model of
the general linear scheme. -/
@[stacks 01KX "invertible matrix locus comparison"]
noncomputable def matrixSpaceOpenIso (R : Type u) [CommRing R] (ι : Type u)
    [Fintype ι] [DecidableEq ι] : (matrixSpaceOpen R ι).toScheme ≅ scheme R ι :=
  basicOpenIsoSpecAway (R := CommRingCat.of (polynomialRing R ι)) (determinant R ι)

/-- The canonical morphism from the general linear scheme to matrix affine space. -/
@[stacks 01KX "general-linear open immersion"]
noncomputable abbrev toMatrixSpace (R : Type u) [CommRing R] (ι : Type u)
    [Fintype ι] [DecidableEq ι] : scheme R ι ⟶ matrixSpace R ι :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (polynomialRing R ι) (coordinateRing R ι)))

/-- The structure morphism from matrix affine space to `Spec(R)`. -/
@[stacks 01KX "matrix-space structure morphism"]
noncomputable abbrev matrixSpaceToBase (R : Type u) [CommRing R] (ι : Type u) :
    matrixSpace R ι ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* polynomialRing R ι))

/-- The structure morphism from the general linear scheme to `Spec(R)`. -/
@[stacks 01KX "general-linear structure morphism"]
noncomputable abbrev toBase (R : Type u) [CommRing R] (ι : Type u)
    [Fintype ι] [DecidableEq ι] : scheme R ι ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (coordinateRing R ι)))

/-- The general linear scheme bundled with its structure morphism to `Spec(R)`. -/
@[stacks 01KX "general-linear scheme over its base"]
noncomputable abbrev schemeOver (R : Type u) [CommRing R] (ι : Type u)
    [Fintype ι] [DecidableEq ι] : Over (Spec (CommRingCat.of R)) :=
  Scheme.OverSpec.affine
    (CommRingCat.ofHom (algebraMap R (coordinateRing R ι)))

namespace HomOver

namespace Compatible

end Compatible

end HomOver

end AlgebraicGeometry.GeneralLinear
