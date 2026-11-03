/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.EffectiveCartier
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.StructureModule
public import ReasLib.CategoryTheory.Monoidal.Invertible.Duality
public import ReasLib.CategoryTheory.Monoidal.Duality.Adjunction

/-! # Sheaves associated to effective Cartier divisors

An invertible ideal determines its tensor inverse, the canonical section dual to
its inclusion, and the negative and difference sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.MonoidalCategory.isInvertibleObject
  (inverse tensorInverseIso inverseTensorIso inverseIsInvertible)
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IdealSubobject

end IdealSubobject

namespace Hom

end Hom

namespace ClosedSubspace

end ClosedSubspace

end AlgebraicGeometry.AlgebraicSpace
