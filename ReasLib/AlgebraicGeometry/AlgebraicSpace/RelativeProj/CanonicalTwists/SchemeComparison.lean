/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionRing
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.Module.Associated.Affine
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Functor
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.TensorProductBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback

/-!
# Scheme comparison of canonical relative-Proj twists

The canonical homogeneous maps are compared on affine opens and positive-degree
charts after arbitrary scheme base change.
-/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The affine open `U ⊂ Z` as a scheme over `S`. -/
def affineOpenOver {Z : Over S} (U : Z.left.affineOpens) : Over S :=
  openOver Z (U : Z.left.Opens)

/-- The underlying scheme of `affineOpenOver U` is the affine open `U`. -/
theorem affineOpenOver_left {Z : Over S} (U : Z.left.affineOpens) :
    (affineOpenOver U).left = (U : Z.left.Opens).toScheme :=
  rfl

/-- An affine open of `Z` is an affine scheme. -/
instance affineOpenOver_isAffine {Z : Over S} (U : Z.left.affineOpens) :
    IsAffine (affineOpenOver U).left :=
  inferInstanceAs (IsAffine U)

/-- The restricted morphism `U ⟶ X` associated to `g : Z ⟶ X`. -/
def affineOpenHom {Z : Over S} (g : ofOver Z ⟶ X) (U : Z.left.affineOpens) :
    ofOver (affineOpenOver U) ⟶ X :=
  ofOverMap (openOverι Z (U : Z.left.Opens)) ≫ g

section AffineScheme
variable {T Z : Over S} (g : ofOver Z ⟶ X) (q : ofOver T ⟶ X)
variable (t : T ⟶ Z) (ht : ofOverMap t ≫ g = q) 

end AffineScheme

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
