/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Pullback

set_option backward.isDefEq.respectTransparency false

/-!
# Pro-étale base change of module sheaves

Base change of weakly étale objects along an arbitrary scheme morphism, and the
induced inverse image of sheaves of modules on small pro-étale sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

variable {Y X : Scheme.{u}}

/-- Base change of the small pro-étale site along a scheme morphism. -/
def baseChange (f : Y ⟶ X) : X.ProEt ⥤ Y.ProEt :=
  MorphismProperty.Over.pullback @WeaklyEtale ⊤ f

/-- Base change along a composite is isomorphic to the composite of the base-change functors. -/
def baseChange_comp {Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    baseChange (g ≫ f) ≅ baseChange f ⋙ baseChange g :=
  MorphismProperty.Over.pullbackComp g f

/-- Base change along the identity is isomorphic to the identity functor. -/
def baseChange_id : baseChange (𝟙 X) ≅ 𝟭 X.ProEt :=
  conjugateIsoEquiv
    (MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ (𝟙 X)
      (inferInstance : WeaklyEtale (𝟙 X)) trivial)
    Adjunction.id
    (MorphismProperty.Over.mapId (P := @WeaklyEtale) (Q := ⊤) X).symm

variable {Λ : Type w} [Ring Λ]

end AlgebraicGeometry.Scheme.ProEt
