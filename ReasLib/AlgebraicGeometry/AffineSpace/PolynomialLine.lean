/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Polynomial.Basic

/-!
# The affine line in polynomial coordinates

The coordinate ring of this model is `Polynomial R`. In particular, ring
homomorphisms given by evaluation induce scheme morphisms via `Spec.map`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- The affine line over a commutative ring with one polynomial coordinate. -/
abbrev polynomialLine (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (.of (Polynomial R))

/-- The polynomial coordinate presentation of the line. -/
theorem polynomialLine_eq (R : Type u) [CommRing R] :
    polynomialLine R = Spec (.of (Polynomial R)) := rfl

/-- The projection to the base spectrum is induced by the constant polynomials. -/
def polynomialLineProjection (R : Type u) [CommRing R] :
    polynomialLine R ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- On coordinate rings the projection is the constant-polynomial map. -/
theorem polynomialLineProjection_eq (R : Type u) [CommRing R] :
    polynomialLineProjection R = Spec.map (CommRingCat.ofHom Polynomial.C) := rfl

/-- The endomorphism of the affine line induced by `X ↦ X ^ n`. -/
def polynomialLinePower (R : Type u) [CommRing R] (n : ℕ) :
    polynomialLine R ⟶ polynomialLine R :=
  Spec.map (CommRingCat.ofHom (Polynomial.expand R n).toRingHom)

end AlgebraicGeometry.Scheme
