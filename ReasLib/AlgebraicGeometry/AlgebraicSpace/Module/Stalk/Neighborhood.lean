/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Category.TopCat.OpenNhds
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Neighborhood
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk

/-!
# Zariski stalks of pulled-back modules on scheme étale neighbourhoods

A scheme étale neighbourhood of a geometric point of an algebraic space identifies the
étale module stalk `F_{xbar}` with the tensor product of the Zariski stalk of `φ* F` against
the étale local ring `𝒪_{X, xbar}`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.GeometricPoint
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleNeighborhood
open TopologicalSpace ModuleCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GeometricPoint.SmallEtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {xbar : GeometricPoint X}

/-- The underlying scheme open of an open neighbourhood of the étale-neighbourhood center. -/
def openNhds_schemeOpens (N : SmallEtaleNeighborhood xbar)
    (U : OpenNhds (X := (N.scheme : TopCat)) N.center) : N.scheme.Opens :=
  ⟨(U.1 : Set N.scheme), U.1.is_open'⟩

end GeometricPoint.SmallEtaleNeighborhood

namespace Modules

open GeometricPoint.SmallEtaleNeighborhood
open etaleLocalRing_etaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {xbar : GeometricPoint X}

end Modules

end AlgebraicGeometry.AlgebraicSpace
