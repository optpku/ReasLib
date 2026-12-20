/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-!
# Affine algebraic spaces and morphisms

This module records affineness for algebraic spaces and their morphisms over a
scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space over `S` is affine if it is representable by an affine
scheme over `S`. -/
@[mk_iff]
class IsAffine {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is an affine scheme over `S` whose associated algebraic space is
  isomorphic to `X`. -/
  exists_affineScheme :
    ∃ (T : Over S), AlgebraicGeometry.IsAffine T.left ∧ Nonempty (X ≅ ofOver T)

namespace IsAffine

end IsAffine

/-- The algebraic space associated to an affine scheme is affine. -/
instance instIsAffine_ofOver {S : Scheme.{u}} (T : Over S)
    [hT : AlgebraicGeometry.IsAffine T.left] : IsAffine (ofOver T) where
  exists_affineScheme := ⟨T, hT, ⟨Iso.refl (ofOver T)⟩⟩

/-- A morphism `f : X ⟶ Y` of algebraic spaces over a scheme `S` is affine if for every
affine scheme `Z` and morphism `Z ⟶ Y`, the fibre product `X ×_Y Z` is
representable by an affine scheme. -/
@[mk_iff]
class Affine {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square for `f` against an affine scheme is
  an affine algebraic space. -/
  pullback_isAffine {Z : Over S} [AlgebraicGeometry.IsAffine Z.left]
      {P : AlgebraicSpace S} {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X} :
      IsPullback pZ pX g f → IsAffine P

namespace Affine

end Affine

end AlgebraicGeometry.AlgebraicSpace
