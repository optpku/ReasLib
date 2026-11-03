/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.BoundedAbove
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.IdealPower.Limit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Above Limits of Ideal-Power Towers

Over a Noetherian ring, boundedness of the first stage propagates uniformly through a Cartesian
ideal-power tower.  This leaf owns boundedness of the limit and invertibility of its concrete
base-change map; the general propagation mechanism lives in `DerivedTower.BoundedAbove`.

@stack 09AU
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTower.BoundedAbove

variable {A : Type u} [CommRing A] {I : Ideal A}

namespace Limit

end Limit

end CategoryTheory.ModuleCat.IdealPowerTower.BoundedAbove
