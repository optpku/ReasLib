/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.OverClass
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace

/-!
# Scheme-theoretic images and dominance of morphisms of algebraic spaces

Scheme-theoretic images are least closed-immersion factorizations of morphisms,
and scheme-theoretic dominance is the universal-property form of a morphism
having the whole target as its scheme-theoretic image.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces is scheme-theoretically dominant when every
closed immersion through which it factors is an isomorphism. -/
@[mk_iff]
class IsSchemeTheoreticallyDominant {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every closed immersion through which `f` factors is an isomorphism. -/
  isIso_of_factors {Z : AlgebraicSpace S} (i : Z ⟶ Y) [IsClosedImmersion i]
      (h : X ⟶ Z) (h_eq : h ≫ i = f) : IsIso i

namespace IsSchemeTheoreticallyDominant

end IsSchemeTheoreticallyDominant

/-- A closed immersion `ι : Z ⟶ Y` is a scheme-theoretic image of `f : X ⟶ Y`
through `toImage : X ⟶ Z` if `toImage ≫ ι = f` and every closed immersion
through which `f` factors admits a unique comparison from `Z`. -/
class IsSchemeTheoreticImage {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y) : Prop where
  /-- The given maps factor `f` through the closed subspace `Z`. -/
  fac : toImage ≫ ι = f
  /-- The comparison `ι : Z ⟶ Y` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion ι
  /-- Any other closed-immersion factorization of `f` admits a unique lift from `Z`. -/
  exists_lift {Z' : AlgebraicSpace S} (toZ' : X ⟶ Z') (ι' : Z' ⟶ Y)
      [IsClosedImmersion ι'] (hfac : toZ' ≫ ι' = f) :
      ∃! lift : Z ⟶ Z', lift ≫ ι' = ι ∧ toImage ≫ lift = toZ'

namespace IsSchemeTheoreticImage

end IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicSpace
