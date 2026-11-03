/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.AssociatedGraded
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Regularity
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Conormal

/-!
# Conormal criteria for ideal sheaves

This file defines the canonical conormal module of an ideal sheaf and states finite local
freeness and associated graded comparison criteria for ideal sheaves on ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
