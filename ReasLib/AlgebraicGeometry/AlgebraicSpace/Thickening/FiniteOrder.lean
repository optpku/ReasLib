/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Power
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder

/-!
# Finite-order thickenings of algebraic spaces

A closed immersion of algebraic spaces is a finite-order thickening when the
associated quasi-coherent ideal sheaf is nilpotent, and an `n`th-order
thickening when the `(n + 1)`st power of that ideal sheaf vanishes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsFiniteOrderThickening

end IsFiniteOrderThickening

namespace IsNthOrderThickening

end IsNthOrderThickening

namespace IsFirstOrderThickening

end IsFirstOrderThickening

end AlgebraicGeometry.AlgebraicSpace
