/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasCharts
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Yoneda

/-!
# Comparison of étale local rings along a scheme étale neighbourhood

An étale neighbourhood `(U, ubar)` of a geometric point `xbar` of an algebraic space `X`, with
`U` a scheme, identifies the étale-site stalk `𝒪_{X, xbar}` with the scheme étale-site stalk
`𝒪_{U, ubar}`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open Functor.relativelyRepresentable

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GeometricPoint.SmallEtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {xbar : GeometricPoint X}

/-- The underlying scheme of an étale neighbourhood in the small étale site. -/
abbrev scheme (N : SmallEtaleNeighborhood xbar) : Scheme.{u} :=
  N.toSite.left.left

/-- The underlying scheme of an étale neighbourhood is the domain of its structure morphism
over `S`. -/
theorem scheme_def (N : SmallEtaleNeighborhood xbar) :
    N.scheme = N.toSite.left.left :=
  rfl

/-- The geometric point of the neighbourhood scheme induced by the chosen lift of `xbar`. -/
def schemeGeometricPoint (N : SmallEtaleNeighborhood xbar) :
    Scheme.GeometricPoint N.scheme where
  toFieldValuedPoint := Scheme.FieldValuedPoint.of xbar.K N.overHom.left
  isAlgClosed := xbar.isAlgClosed

/-- The scheme morphism of `schemeGeometricPoint N` is the underlying morphism of the chosen
lift. -/
theorem schemeGeometricPoint_hom (N : SmallEtaleNeighborhood xbar) :
    (schemeGeometricPoint N).hom = N.overHom.left :=
  rfl

/-- The center of the neighbourhood geometric point, as a point of the neighbourhood scheme. -/
abbrev center (N : SmallEtaleNeighborhood xbar) : N.scheme :=
  (schemeGeometricPoint N).image

/-- The center of an étale neighbourhood is the image of its scheme geometric point. -/
theorem center_eq_image (N : SmallEtaleNeighborhood xbar) :
    N.center = (schemeGeometricPoint N).image :=
  rfl

end GeometricPoint.SmallEtaleNeighborhood

open GeometricPoint GeometricPoint.SmallEtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {xbar : GeometricPoint X}

namespace etaleLocalRing_etaleNeighborhood

end etaleLocalRing_etaleNeighborhood

end AlgebraicGeometry.AlgebraicSpace
