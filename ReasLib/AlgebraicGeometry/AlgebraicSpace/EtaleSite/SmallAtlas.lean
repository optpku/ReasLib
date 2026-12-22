/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! # An explicit small affine-étale atlas site below module pullback

Charts use actual scheme arrows and the supplied atlas map. No module
restriction, selected inverse image, or meromorphic owner is imported.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme over `S` underlying an object of the small étale site of `U`. -/
def schemeEtaleOverObj {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) : Over S :=
  Over.mk (W.hom ≫ U.hom)

/-- The morphism `ofOver (schemeEtaleOverObj U W) ⟶ ofOver U` induced by `W.hom`. -/
def schemeEtaleOverHom {S : Scheme.{u}} (U : Over S) (W : U.left.Etale) :
    schemeEtaleOverObj U W ⟶ U :=
  Over.homMk W.hom rfl

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.SmallAtlas

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : Over S) (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a]

theorem charts_essentiallySmall : EssentiallySmall.{u} U.left.AffineEtale := by infer_instance

def Index : Type u := @SmallModel.{u} U.left.AffineEtale _ (charts_essentiallySmall U)

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.SmallAtlas

namespace AlgebraicGeometry.AlgebraicSpace.AtlasInput

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- Input representable étaleness is the required actual chart property. -/
instance etale : AlgebraicSpace.Etale (map X) where
  of_etale φ hφ := by
    -- Local instance justification (proof-local temporary data): Lift etale composition stability to Over S inside the atlas covering proof, with the component morphisms unchanged.
    let : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
        MorphismProperty (Over S)).IsStableUnderComposition :=
      { comp_mem := fun {A B C} f g hf hg ↦ by
          -- Local instance justification (proof-local temporary data): Expose the supplied etale certificate hf for the first underlying scheme map in this composition proof.
          let : AlgebraicGeometry.Etale f.left := hf
          -- Local instance justification (proof-local temporary data): Expose the supplied etale certificate hg for the second underlying scheme map in this composition proof.
          let : AlgebraicGeometry.Etale g.left := hg
          change AlgebraicGeometry.Etale (f.left ≫ g.left)
          infer_instance }
    exact (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf.comp_mem
      φ (map X) hφ (representableEtale X)

end AlgebraicGeometry.AlgebraicSpace.AtlasInput
