/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackSmallSource
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Topos
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

/-!
# The opens ringed site of a ringed space

This module provides the canonical passage from a ringed space to the ringed site of its open
subsets.  It also records the additivity and adjointness properties of the induced module functors.
-/

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite
open scoped RingedSite.Hom RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace opensRingedSiteHom

end opensRingedSiteHom

namespace opensRingedSiteHom

end opensRingedSiteHom

end AlgebraicGeometry.RingedSpace
