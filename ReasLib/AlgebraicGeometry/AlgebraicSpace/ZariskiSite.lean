/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion

/-!
# Small Zariski site of an algebraic space

The small Zariski site of an algebraic space `F` is the category of open subspaces of
`F`, with covering families the Zariski coverings of those open subspaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The underlying category of the small Zariski site of an algebraic space: objects are open
immersions into `F`, and morphisms are triangles over `F`. -/
abbrev smallZariskiSite {S : Scheme.{u}} (F : AlgebraicSpace S) :=
  MorphismProperty.Over
    (fun {X Y : AlgebraicSpace S} (f : X ⟶ Y) ↦ IsOpenImmersion f) ⊤ F

instance smallZariskiSite.instCategory {S : Scheme.{u}} (F : AlgebraicSpace S) :
    Category.{u + 1, u + 1} (smallZariskiSite F) :=
  MorphismProperty.Comma.instCategory (Functor.id (AlgebraicSpace S)) (Functor.fromPUnit.{0} F)
    (fun {X Y : AlgebraicSpace S} (f : X ⟶ Y) ↦ IsOpenImmersion f) ⊤ ⊤

/-- The canonical forgetful functor from the small Zariski site of `F` to `Over F`. -/
abbrev smallZariskiForget {S : Scheme.{u}} (F : AlgebraicSpace S) :
    smallZariskiSite F ⥤ Over F :=
  MorphismProperty.Over.forget
    (fun {X Y : AlgebraicSpace S} (f : X ⟶ Y) ↦ IsOpenImmersion f) ⊤ F

/-- The canonical forgetful functor from the small Zariski site of `F` to algebraic spaces over
`S`. -/
abbrev smallZariskiToSpace {S : Scheme.{u}} (F : AlgebraicSpace S) :
    smallZariskiSite F ⥤ AlgebraicSpace S :=
  smallZariskiForget F ⋙ CategoryTheory.Over.forget F

/-- The Zariski precoverage on open subspaces of `F`: covering presieves are those presented by
a small family of morphisms whose coproduct of functors of points is locally surjective as fppf
sheaves. -/
def smallZariskiPrecoverage {S : Scheme.{u}} (F : AlgebraicSpace S) :
    Precoverage (smallZariskiSite F) where
  coverings U :=
    { R | ∃ (I : Type u) (_ : Small.{u} I) (V : I → smallZariskiSite F) (f : ∀ i, V i ⟶ U),
        R = Presieve.ofArrows V f ∧
          Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
            (Sigma.desc (f := fun i ↦ (V i).left.functorOfPoints) fun i ↦
              ((f i).left : (V i).left.functorOfPoints ⟶ U.left.functorOfPoints)) }

/-- The small Zariski topology of an algebraic space `F` is the Grothendieck topology generated
by Zariski covering families of open subspaces of `F`. -/
def smallZariskiTopology {S : Scheme.{u}} (F : AlgebraicSpace S) :
    GrothendieckTopology (smallZariskiSite F) :=
  (smallZariskiPrecoverage F).toGrothendieck

end AlgebraicGeometry.AlgebraicSpace
