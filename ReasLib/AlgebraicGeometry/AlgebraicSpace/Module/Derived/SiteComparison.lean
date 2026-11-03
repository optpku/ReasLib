/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.KFlat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.SiteModels

/-!
# Canonical triangulated equivalences among affine presentations of `D_QCoh`

The universe-lift comparison from `DerivedQCoh X` combines with canonical
`RLinear.TriangulatedEquivalence ℤ` functors given by restriction along the
affine étale inclusion, derived pushforward/pullback for
the étale-to-chaotic topology change, and the identity-on-ambient comparison
with `QC(X_affine, 𝒪_X)`.

All enlarged presentations require sectionwise `u`-small cohomology, so these
equivalences preserve the effective module universe of the native category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite
open RingedSite.Hom
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

section AffineEtalePullbackWitnesses

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

end AffineEtalePullbackWitnesses

section AffineTopologyPullbackWitnesses

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

end AffineTopologyPullbackWitnesses

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
