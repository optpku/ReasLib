/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic

/-!
# Quasi-affine morphisms of algebraic spaces

A morphism of algebraic spaces is quasi-affine when every fibre product against an
affine scheme over the target is representable by a quasi-affine scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space over `S` is quasi-affine if it is representable by a
quasi-affine scheme over `S`. -/
@[mk_iff]
class IsQuasiAffine {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a quasi-affine scheme over `S` whose associated algebraic space is
  isomorphic to `X`. -/
  exists_iso :
    ∃ (T : Over S), Nonempty (X ≅ ofOver T) ∧ T.left.IsQuasiAffine

namespace IsQuasiAffine

end IsQuasiAffine

/-- The algebraic space associated to a quasi-affine scheme is quasi-affine. -/
instance instIsQuasiAffine_ofOver {S : Scheme.{u}} (T : Over S)
    [hT : T.left.IsQuasiAffine] : IsQuasiAffine (ofOver T) where
  exists_iso := ⟨T, ⟨Iso.refl (ofOver T)⟩, hT⟩

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is quasi-affine if for every
affine scheme `Z` and morphism `Z ⟶ Y`, the fibre product `X ×_Y Z` is
representable by a quasi-affine scheme. -/
@[mk_iff]
class QuasiAffine {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square for `f` against an affine scheme is
  a quasi-affine algebraic space. -/
  pullback_isQuasiAffine {Z : Over S} [IsAffine Z.left] {P : AlgebraicSpace S}
      {g : ofOver Z ⟶ Y} {pZ : P ⟶ ofOver Z} {pX : P ⟶ X} :
      IsPullback pZ pX g f → IsQuasiAffine P

namespace QuasiAffine

end QuasiAffine

namespace QuasiAffine

end QuasiAffine

end AlgebraicGeometry.AlgebraicSpace
