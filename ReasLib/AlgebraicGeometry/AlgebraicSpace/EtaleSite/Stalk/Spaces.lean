/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.ColimitType
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood

/-!
# Spaces-étale stalks and comparison with small-étale stalks

A presheaf on `smallEtaleSite X` has a right Kan extension to `spacesEtaleSite X` along
`smallEtaleToSpaces.op`. Its colimit over all étale neighborhoods is canonically isomorphic to
the small-étale stalk. For a sheaf, `correspondingSpacesSheaf` identifies this extension with
the underlying presheaf of the corresponding spaces-étale sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The diagram of sections of a spaces-étale presheaf over all étale neighborhoods of a
geometric point. -/
def spacesSectionsDiagram (xbar : GeometricPoint X)
    (F' : (spacesEtaleSite X)ᵒᵖ ⥤ Type (u + 1)) :
    (EtaleNeighborhood xbar)ᵒᵖ ⥤ Type (u + 1) :=
  (Functor.Elements.π (etaleLiftFunctor xbar)).op ⋙ F'

/-- The colimit of a spaces-étale presheaf over all étale neighborhoods of a geometric point. -/
def spacesEtaleStalk (xbar : GeometricPoint X)
    (F' : (spacesEtaleSite X)ᵒᵖ ⥤ Type (u + 1)) : Type (u + 1) :=
  (spacesSectionsDiagram xbar F').ColimitType

/-- The germ map from sections over an étale neighborhood to the spaces-étale stalk. -/
def toSpacesEtaleStalk {xbar : GeometricPoint X} {F' : (spacesEtaleSite X)ᵒᵖ ⥤ Type (u + 1)}
    (U : EtaleNeighborhood xbar) (σ : F'.obj (op U.toSpacesEtale)) :
    spacesEtaleStalk xbar F' :=
  (spacesSectionsDiagram xbar F').ιColimitType (op U) σ

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
