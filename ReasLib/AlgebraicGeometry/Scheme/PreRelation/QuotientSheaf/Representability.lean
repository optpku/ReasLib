/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Sites.LocallySurjective

/-!
# Representability of quotient sheaves

This module constructs the canonical comparison from a quotient sheaf of a scheme
pre-relation to a representable sheaf and gives a local-surjectivity criterion for that
comparison to be an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- The map `(P.t, P.s) : P.left ⟶ U ×_M U` induced by an equalizing morphism. -/
noncomputable def kernelPairLift {S : Scheme.{u}} {U M : Over S}
    (P : PreRelation U) (q : U ⟶ M) (h_equalizes : P.t ≫ q = P.s ≫ q) :
    P.left ⟶ pullback q q :=
  pullback.lift P.t P.s h_equalizes

end AlgebraicGeometry.Scheme.PreRelation
