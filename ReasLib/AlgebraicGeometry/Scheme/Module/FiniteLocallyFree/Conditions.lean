/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberRank

/-!
# Conditions characterizing finite locally free scheme modules

This leaf packages the individual predicates occurring in the finite-local-freeness criterion for
quasi-coherent modules on schemes.  The primitive stalkwise-free and fiber-rank notions remain
owned by the ringed-space and locally-ringed-space layers.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A scheme module that is locally free and of finite type. -/
class LocallyFreeFiniteType (ℱ : X.Modules) : Prop extends
    SheafOfModules.IsLocallyFree
      (J := Opens.grothendieckTopology X.toRingedSpace)
      (R := X.toRingedSpace.ringCatSheaf) ℱ,
    ℱ.IsFiniteType

end AlgebraicGeometry.Scheme.Modules
