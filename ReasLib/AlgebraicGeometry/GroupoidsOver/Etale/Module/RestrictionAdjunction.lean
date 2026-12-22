/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.Module.Internal.ChangeOfRings
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.CategoryTheory.Fibered.Presheaf.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.SmallEtale
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Sites
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasCharts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-! # Module inverse image from a representing small étale site -/

@[expose] public section

set_option backward.privateInPublic true

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
  CategoryTheory.Limits Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.PiModulePullback

variable {S : Scheme.{u}} {F : AlgebraicSpace S} {X : GroupoidsOver S}

private instance etaleWeakSheafify (X : GroupoidsOver S) :
    HasWeakSheafify X.etaleTopology AddCommGrpCat.{u} :=
  Sheafification.Etale.stackHasWeakSheafify X

end AlgebraicGeometry.GroupoidsOver.PiModulePullback
