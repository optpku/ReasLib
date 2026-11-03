/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Torsion.At
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.RankOne
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-free cohomology stalks of the derived eta functor

The reusable core is the stalkwise form of the Berthelot-Ogus cohomology formula.  Pointwise
torsion freeness removes the torsion quotient, and a locally principal regular ideal makes the
remaining integral tensor power free of rank one at the chosen stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite.IdealSheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived
