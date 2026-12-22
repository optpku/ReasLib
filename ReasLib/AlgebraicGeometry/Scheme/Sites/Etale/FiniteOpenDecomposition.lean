/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Normal

/-!
# Finite open decompositions of affine étale objects

`HasFiniteOpenDecomposition X` says that every affine scheme étale over
`X` admits a presentation as a finite coproduct of schemes equipped with
open immersions into `X`. The coproduct isomorphism intertwines the given
étale structure map with the map induced by these open immersions, so the
decomposition is over `X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- An affine étale object over a scheme is a finite disjoint union of open subschemes. -/
def HasFiniteOpenDecomposition (X : Scheme.{u}) : Prop :=
  ∀ (U : X.Etale) [IsAffine U.left],
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → Scheme.{u}) (e : U.left ≅ ∐ V)
      (j : ∀ i, V i ⟶ X),
      (∀ i, IsOpenImmersion (j i)) ∧ e.hom ≫ Sigma.desc j = U.hom

end AlgebraicGeometry.Scheme.Etale
