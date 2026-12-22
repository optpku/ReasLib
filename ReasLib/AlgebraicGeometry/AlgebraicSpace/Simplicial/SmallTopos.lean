/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.AffineCoverBasis
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Derived
public import Mathlib.CategoryTheory.Adjunction.Triple
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasRinged
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.ModuleSheafification
public import ReasLib.CategoryTheory.Sites.Simplicial.SheafSystem
public import ReasLib.CategoryTheory.Sites.Topos.TwoMorphism
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.EssentiallySmall

/-! # Small-coefficient total topoi and their augmentations -/

set_option backward.privateInPublic true

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialSites
open CategoryTheory.SimplicialObject
open AlgebraicGeometry.AlgebraicSpace.Fppf.AffineCoverBasis
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

/-- A coded chart is inserted in the same degree as the object it covers. -/
private def totalChart (Y : sliceTotalSite U) (c : ChartCode Y.fiber.left) : sliceTotalSite U :=
  (Grothendieck.ι (sliceDiagram U) Y.base).obj (overChart Y.fiber c)

/-- The covering arrow of a coded chart has identity simplicial degree. -/
private def totalChartMap (Y : sliceTotalSite U) (c : ChartCode Y.fiber.left) :
    totalChart U Y c ⟶ Y :=
  (Grothendieck.ι (sliceDiagram U) Y.base).map (overChartMap Y.fiber c)

/-- The underlying covering morphism is the coded chart morphism. -/
private theorem totalChartMap_left (Y : sliceTotalSite U) (c : ChartCode Y.fiber.left) :
    (totalChartMap U Y c).fiber.left = (chart c).hom := by
  change (eqToHom _ ≫ overChartMap Y.fiber c).left = _
  rw [Over.comp_left, Over.eqToHom_left]
  change 𝟙 _ ≫ (chart c).hom = _
  exact Category.id_comp _

/-- A coded factorization gives the actual chart morphism over the degree map of a total arrow. -/
private def totalLiftMap {Y Z : sliceTotalSite U} (f : Y ⟶ Z)
    {d : ChartCode Y.fiber.left} {c : ChartCode Z.fiber.left}
    (l : Lift f.fiber.left d c) : totalChart U Y d ⟶ totalChart U Z c where
  base := f.base
  fiber := Over.homMk (liftMap (f := f.fiber.left) l) (by
    change liftMap (f := f.fiber.left) l ≫ ((chart c).hom ≫ Z.fiber.hom) =
      ((chart d).hom ≫ Y.fiber.hom) ≫ U.map f.base
    rw [← Category.assoc, liftMap_w, Category.assoc, Over.w f.fiber, Category.assoc]
    rfl)

/-- Underlying maps of total arrows compose without changing their carriers. -/
private theorem totalFiber_comp_left {Y Z W : sliceTotalSite U}
    (f : Y ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).fiber.left = f.fiber.left ≫ g.fiber.left := by
  change (eqToHom _ ≫ (Over.map (U.map g.base)).map f.fiber ≫ g.fiber).left = _
  simp only [Over.comp_left, Over.eqToHom_left, Over.map_map_left,
    eqToHom_refl, Category.id_comp]
  change 𝟙 Y.fiber.left ≫ f.fiber.left ≫ g.fiber.left = _
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- A lifted chart morphism has the prescribed composite to the covered object. -/
private theorem totalLiftMap_w {Y Z : sliceTotalSite U} (f : Y ⟶ Z)
    {d : ChartCode Y.fiber.left} {c : ChartCode Z.fiber.left}
    (l : Lift f.fiber.left d c) :
    totalLiftMap U f l ≫ totalChartMap U Z c = totalChartMap U Y d ≫ f := by
  dsimp only [totalChart] at *
  apply Grothendieck.ext _ _ (by
    change f.base ≫ 𝟙 Z.base = 𝟙 Y.base ≫ f.base
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  apply Over.OverMorphism.ext
  change (eqToHom _ ≫ (totalLiftMap U f l ≫ totalChartMap U Z c).fiber).left = _
  rw [Over.comp_left, Over.eqToHom_left]
  change 𝟙 _ ≫ (totalLiftMap U f l ≫ totalChartMap U Z c).fiber.left = _
  rw [Category.id_comp]
  rw [totalFiber_comp_left, totalFiber_comp_left]
  rw [totalChartMap_left, totalChartMap_left]
  exact liftMap_w (S := S) (X := Z.fiber.left) (Y := Y.fiber.left)
    (f := f.fiber.left) (d := d) (c := c) l

set_option backward.isDefEq.respectTransparency false in
/-- A total slice arrow is determined by its degree map and its underlying algebraic-space map. -/
private instance totalFppfLocallySmall : LocallySmall.{u} (sliceTotalSite U) where
  hom_small Y Z := small_of_injective
    (f := fun f : Y ⟶ Z ↦
      (f.base, equivShrink.{u} (Y.fiber.left ⟶ Z.fiber.left) f.fiber.left)) (by
        intro f g e
        apply Grothendieck.ext _ _ (congrArg Prod.fst e)
        apply Over.OverMorphism.ext
        change (eqToHom _ ≫ f.fiber).left = g.fiber.left
        rw [Over.comp_left, Over.eqToHom_left]
        change 𝟙 _ ≫ f.fiber.left = g.fiber.left
        exact (Category.id_comp _).trans
          ((equivShrink (Y.fiber.left ⟶ Z.fiber.left)).injective (congrArg Prod.snd e)))

variable {X : AlgebraicSpace S} (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

/-- Pullback to a specified degree, included in the total slice category. -/
def fppfAugmentationStage (n : SimplexCategory) : Over X ⥤ sliceTotalSite U :=
  Over.pullback (a.app (op n)) ⋙ Grothendieck.ι (sliceDiagram U) (op n)

set_option backward.isDefEq.respectTransparency false in
/-- A coface induces the cartesian arrow between the corresponding pullbacks. -/
private def fppfCofaceArrow (V : Over X) (i : Fin 2) :
    (fppfAugmentationStage U a ⦋1⦌).obj V ⟶
      (fppfAugmentationStage U a ⦋0⦌).obj V where
  base := (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌).op
  fiber := Over.homMk
    (pullback.lift (pullback.fst V.hom (a.app (op ⦋1⦌)))
      (pullback.snd V.hom (a.app (op ⦋1⦌)) ≫ U.map (SimplexCategory.δ i).op)
      (by
        rw [Category.assoc, (a.naturality (SimplexCategory.δ i).op).trans (Category.comp_id _)]
        exact pullback.condition))
    (pullback.lift_snd _ _ _)

/-- The cartesian coface arrows are natural in the object over the augmentation target. -/
private abbrev FppfCofaceLaw : Prop :=
  ∀ (i : Fin 2) {V W : Over X} (f : V ⟶ W),
    (fppfAugmentationStage U a ⦋1⦌).map f ≫ fppfCofaceArrow U a W i =
      fppfCofaceArrow U a V i ≫ (fppfAugmentationStage U a ⦋0⦌).map f

/-- The cartesian arrows form a natural transformation between the two stage pullbacks. -/
private def fppfCoface (hc : FppfCofaceLaw U a) (i : Fin 2) :
    fppfAugmentationStage U a ⦋1⦌ ⟶ fppfAugmentationStage U a ⦋0⦌ where
  app V := fppfCofaceArrow U a V i
  naturality _ _ f := hc i f

end AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients

end
