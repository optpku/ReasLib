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
public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection

/-!
# Stalks of meromorphic functions on algebraic spaces

The stalk `𝒦_{X, x̄}` of the meromorphic-function sheaf at a geometric point, and the
stalk submonoid `𝒮_{x̄}` of regular étale sections, are the fibers of `𝒦_X` and `𝒮_X`
along `toSmallEtalePoint`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Small colimits of commutative rings exist in universe `u + 1`, so site-point fibers of
lifted étale ring sheaves are available. -/
instance hasColimitsOfSize_commRingCat_succ :
    HasColimitsOfSize.{u, u} CommRingCat.{u + 1} :=
  hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} CommRingCat.{u + 1}

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
