/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Simplicial
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LowerShriek.Triangulated
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived lower shriek on a simplicial site

This file owns the reusable simplicial specialization of the projection lower-shriek.  The
underlying additive-sheaf functor and the derived inverse image are imported canonical owners;
the chapter only needs the short `lowerShriek` name.
-/

@[expose] public section

open CategoryTheory
-- Use the existing standard localization for the actual ring-sheaf module carrier.

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSite.Derived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [UnivLE.{max u v, w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasSheafify (SimplicialSite.topology J) AddCommGrpCat.{w}]
variable [GrothendieckTopology.WEqualsLocallyBijective
  (SimplicialSite.topology J) AddCommGrpCat.{w}]
variable [GrothendieckTopology.HasSheafCompose (SimplicialSite.topology J)
  (forget₂ CommRingCat.{w} RingCat.{w})]

/- The repeated lower-shriek expression is available under a scoped source-facing notation. -/
set_option quotPrecheck false in
scoped[SimplicialSite] notation:max "Lπ![" A:max "]" =>
  _root_.CategoryTheory.SimplicialSite.Derived.lowerShriek A

end CategoryTheory.SimplicialSite.Derived
