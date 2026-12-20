/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Elements
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.CategoryTheory.CategoryOfElements.Section

/-!
# Étale neighborhoods of a geometric point of an algebraic space

An étale neighborhood of a geometric point `xbar` of an algebraic space `X` is an étale
morphism of algebraic spaces into `X` together with a chosen lift of `xbar`. Morphisms are
`X`-morphisms that preserve the chosen lifts.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

instance spacesEtaleSite.instCategory {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Category.{u + 1, u + 1} (spacesEtaleSite X) :=
  MorphismProperty.Comma.instCategory (Functor.id (AlgebraicSpace S)) (Functor.fromPUnit.{0} X)
    (@AlgebraicGeometry.AlgebraicSpace.Etale S) ⊤ ⊤

namespace GeometricPoint

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The functor on the étale slice of algebraic spaces over `X` sending `U` to the type of lifts
of a geometric point through `U.hom`. -/
abbrev etaleLiftFunctor (xbar : GeometricPoint X) : spacesEtaleSite X ⥤ Type (u + 1) :=
  MorphismProperty.Over.forget (@Etale S) ⊤ X ⋙ coyoneda.obj (op (Over.mk xbar.hom))

/-- The étale neighborhoods of a geometric point, represented by the category of elements of
the lift functor on the étale slice of algebraic spaces. -/
abbrev EtaleNeighborhood (xbar : GeometricPoint X) :=
  (etaleLiftFunctor xbar).Elements

namespace EtaleNeighborhood

variable {xbar : GeometricPoint X}

/-- The object of the étale site of algebraic spaces underlying an étale neighborhood. -/
abbrev toSpacesEtale (U : EtaleNeighborhood xbar) : spacesEtaleSite X :=
  U.obj

/-- The algebraic space underlying an étale neighborhood. -/
abbrev space (U : EtaleNeighborhood xbar) : AlgebraicSpace S :=
  U.toSpacesEtale.left

/-- The structure morphism of an étale neighborhood, as an étale morphism of algebraic spaces
into `X`. -/
abbrev hom (U : EtaleNeighborhood xbar) : U.space ⟶ X :=
  U.toSpacesEtale.hom

/-- The chosen lift of a geometric point to an étale neighborhood. -/
abbrev lift (U : EtaleNeighborhood xbar) : ofOver xbar.overObj ⟶ U.space :=
  U.val.left

/-- Reconstruct the geometric point of an étale neighborhood from its chosen lift, using the
same source field as `xbar`. -/
def geometricPoint (U : EtaleNeighborhood xbar) : GeometricPoint U.space where
  K := xbar.K
  structureHom := xbar.structureHom
  hom := U.lift
  isAlgClosed := xbar.isAlgClosed

/-- Construct an étale neighborhood from an étale algebraic space over `X` and a lift of the
geometric point. -/
def of (U : spacesEtaleSite X) (u : ofOver xbar.overObj ⟶ U.left)
    (hu : u ≫ U.hom = xbar.hom) : EtaleNeighborhood xbar :=
  Functor.elementsMk (etaleLiftFunctor xbar) U
    (Over.homMk u hu :
      Over.mk xbar.hom ⟶ (MorphismProperty.Over.forget (@Etale S) ⊤ X).obj U)

/-- A morphism of étale neighborhoods is a morphism in the category of elements, hence an
`X`-morphism preserving the chosen lifts. -/
abbrev Hom (V U : EtaleNeighborhood xbar) :=
  V ⟶ U

namespace Hom

/-- The morphism of étale algebraic spaces over `X` underlying a morphism of étale
neighborhoods. -/
abbrev toSpacesEtaleHom {V U : EtaleNeighborhood xbar} (f : Hom V U) :
    V.toSpacesEtale ⟶ U.toSpacesEtale :=
  f.val

/-- The morphism of algebraic spaces underlying a morphism of étale neighborhoods. -/
abbrev spaceHom {V U : EtaleNeighborhood xbar} (f : Hom V U) : V.space ⟶ U.space :=
  f.toSpacesEtaleHom.left

/-- Construct a morphism of étale neighborhoods from an étale `X`-morphism preserving the
selected lifts. -/
def of {V U : EtaleNeighborhood xbar} (f : V.toSpacesEtale ⟶ U.toSpacesEtale)
    (hf : V.lift ≫ f.left = U.lift) : Hom V U :=
  Functor.Elements.homOfMap V U f (Over.OverMorphism.ext hf)

end Hom

end EtaleNeighborhood

end GeometricPoint

end AlgebraicGeometry.AlgebraicSpace
