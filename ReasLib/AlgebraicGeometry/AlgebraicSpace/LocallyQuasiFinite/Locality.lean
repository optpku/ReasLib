/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Locality of quasi-finiteness for algebraic spaces

Local finite type together with local quasi-finiteness can be tested pointwise,
on scheme-valued base changes, on étale atlases, and on Zariski coverings.
The pointwise predicate `QuasiFiniteAt` records only weak local quasi-finiteness,
without a local-finite-type requirement.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace LocallyQuasiFinite

/-- Every base change along a morphism from a scheme is locally of finite
type and locally quasi-finite. -/
def baseChangeOnSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
    LocallyOfFiniteType (pullbackAlongScheme.snd f g) ∧
      LocallyQuasiFinite (pullbackAlongScheme.snd f g)

/-- Every base change along a morphism from an affine scheme is locally of
finite type and locally quasi-finite. -/
def baseChangeOnAffineSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
    IsAffine Z.left → LocallyOfFiniteType (pullbackAlongScheme.snd f g) ∧
      LocallyQuasiFinite (pullbackAlongScheme.snd f g)

/-- Every commutative scheme square with étale vertical arrows has locally
of finite type and locally quasi-finite top arrow. -/
def forallEtaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∀ {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V),
    (over (@AlgebraicGeometry.Etale)).presheaf a →
      (over (@AlgebraicGeometry.Etale)).presheaf b →
        a ≫ f = yoneda.map h ≫ b →
          AlgebraicGeometry.LocallyOfFiniteType h.left ∧
            AlgebraicGeometry.LocallyQuasiFinite h.left

/-- There are Zariski coverings of the target and of each inverse image such
that every restricted morphism is locally of finite type and locally
quasi-finite. -/
def existsZariskiCover {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∃ 𝒱 : ZariskiCover.{u, v} Y, ∀ i : 𝒱.I₀,
    ∃ 𝒰 : ZariskiCover.{u, v} (Limits.pullback f (𝒱.f i)), ∀ j : 𝒰.I₀,
      LocallyOfFiniteType (𝒰.f j ≫ Limits.pullback.snd f (𝒱.f i)) ∧
        LocallyQuasiFinite (𝒰.f j ≫ Limits.pullback.snd f (𝒱.f i))

end LocallyQuasiFinite

end AlgebraicGeometry.AlgebraicSpace
