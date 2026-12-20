/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward

/-!
# Changing a factor of a Fourier–Mukai fiber product

For schemes over `Spec R`, `pullbackMapFst` is the map
`X' ×_{R} Y ⟶ X ×_{R} Y` induced by a morphism `X' ⟶ X`.
The map `pullbackMapSnd` changes the second factor and keeps the first fixed.
-/

/-!
## Affine projections in Fourier–Mukai constructions

If `X` is affine, the projection `X ×_{R} Y ⟶ Y` of schemes over
`Spec R` is affine. The instance `isAffineHom_pullback_snd` obtains this
by base-changing the affine structure morphism of `X`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ Spec (CommRingCat.of R))

/-- If `X` is affine, then the second projection of `Limits.pullback x y` is an
affine morphism. -/
instance isAffineHom_pullback_snd [IsAffine X] :
    IsAffineHom (Limits.pullback.snd x y) := by
  letI : MorphismProperty.IsStableUnderBaseChange
      (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback x y) (isAffineHom_of_isAffine x)

end AlgebraicGeometry.Scheme.QCoh

end

end

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R]
variable {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ Spec (CommRingCat.of R))

/-- The morphism `f × id_Y` between the corresponding fiber products. -/
noncomputable def pullbackMapFst {X' : Scheme.{u}} (f : X' ⟶ X) :
    Limits.pullback (f ≫ x) y ⟶ Limits.pullback x y :=
  Limits.pullback.map (f ≫ x) y x y f (𝟙 Y) (𝟙 _)
    (Category.comp_id (f ≫ x))
    ((Category.comp_id y).trans (Category.id_comp y).symm)

/-- The morphism `id_X × g` between the corresponding fiber products. -/
noncomputable def pullbackMapSnd {Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    Limits.pullback x (g ≫ y) ⟶ Limits.pullback x y :=
  Limits.pullback.map x (g ≫ y) x y (𝟙 X) g (𝟙 _)
    ((Category.comp_id x).trans (Category.id_comp x).symm)
    (Category.comp_id (g ≫ y))

end AlgebraicGeometry.Scheme.QCoh
