/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Product

/-!
# Powers of ideal sheaves on algebraic spaces

Ideal powers are iterated images of the ideal-sheaf action on the structure module.
Vanishing of a fixed power of an ideal sheaf is expressed uniformly on the
objects of the small étale site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IdealSubobject

end IdealSubobject

namespace IsQuasiCoherent

end IsQuasiCoherent

end AlgebraicGeometry.AlgebraicSpace
