/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.CommSq

/-!
# Maps from open subschemes to polynomial affine space

For a scheme `X` over `Spec R`, an `Object` consists of an open subscheme of `X`,
a scheme isomorphic over `Spec R` to a polynomial affine space, and a morphism
from the open subscheme to that scheme over `Spec R`. A family of global
sections on the open subscheme defines such a morphism to affine space with
coordinates indexed by the family. `Object.commSq` records compatibility with
the inclusion of the open subscheme and the structure maps to `Spec R`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Over.Polynomial

variable (R : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec R)]

/-- An object consists of an open subscheme of `X`, an actual scheme over `Spec R`,
an arrow from the open subscheme to that scheme, and a presentation of the scheme
as a polynomial affine space over `Spec R`. -/
structure Object where
  /-- The open subscheme of `X`. -/
  U : X.Opens
  /-- The actual scheme at the affine-space vertex. -/
  A : Scheme.{u}
  /-- The structure morphism of the vertex to `Spec R`. -/
  toBase : A ⟶ Spec R
  /-- The morphism from the open subscheme to the affine-space vertex. -/
  toAffine : U.toScheme ⟶ A
  /-- The vertex is isomorphic over `Spec R` to a standard polynomial affine space. -/
  isAffineSpace :
    ∃ ι : Type u,
      Nonempty (CategoryTheory.Over.mk toBase ≅
        CategoryTheory.Over.mk (𝔸(ι; Spec R) ↘ Spec R))
  /-- The square formed by the two displayed morphisms commutes. -/
  w : toAffine ≫ toBase = U.ι ≫ X ↘ Spec R

namespace Object

variable {R X}

/-- The object determined by an open subscheme and a family of global sections on it. -/
def ofVector (U : X.Opens) (ι : Type u) (v : ι → Γ(U.toScheme, ⊤)) : Object R X where
  U := U
  A := 𝔸(ι; Spec R)
  toBase := 𝔸(ι; Spec R) ↘ Spec R
  toAffine := AffineSpace.homOfVector (U.toScheme ↘ Spec R) v
  isAffineSpace := ⟨ι, ⟨CategoryTheory.Iso.refl _⟩⟩
  w := AffineSpace.homOfVector_over (U.toScheme ↘ Spec R) v

/-- The commuting square associated to an object. -/
def commSq (obj : Object R X) :
    CommSq obj.toAffine obj.U.ι obj.toBase (X ↘ Spec R) :=
  ⟨obj.w⟩

end Object

end AlgebraicGeometry.Scheme.Over.Polynomial
