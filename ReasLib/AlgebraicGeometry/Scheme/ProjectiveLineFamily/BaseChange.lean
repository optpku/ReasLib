/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineFamily

/-- The morphism between relative projective-line families induced by a morphism over the
base. -/
noncomputable def map {S : Scheme.{u}} {X X' : Over S} (g : X' ⟶ X) :
    space X' ⟶ space X :=
  pullback.map X'.hom (ProjectiveSpace.toBase 1 S)
    X.hom (ProjectiveSpace.toBase 1 S) g.left (𝟙 _) (𝟙 _)
    ((Category.comp_id X'.hom).trans (Over.w g).symm)
    ((Category.comp_id (ProjectiveSpace.toBase 1 S)).trans
      (Category.id_comp (ProjectiveSpace.toBase 1 S)).symm)

/-- The inverse image in a compactification of the projective-line family over a
closed subscheme. -/
def deformationCenterInclusion
    {S : Scheme.{u}} {X : Over S} {Z W : Scheme.{u}}
    (i : Z ⟶ X.left) (b : W ⟶ ProjectiveLineFamily.space X) :
    pullback b (ProjectiveLineFamily.map
      (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X)) ⟶ W :=
  pullback.fst b (ProjectiveLineFamily.map
    (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X))

end AlgebraicGeometry.ProjectiveLineFamily
