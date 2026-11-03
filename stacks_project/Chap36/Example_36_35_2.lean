/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative.OverField

@[expose] public section

open CategoryTheory DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.SchemeOverField

open RingedSpace RingedSpace.ModuleDerived

/- Example 36.35.2 (1): over a field, relative perfection for a derived module on a
finite-presentation scheme is equivalent to boundedness and pseudo-coherence. -/

/- Example 36.35.2 (2): over a field, relative perfection for a derived module on a
finite-presentation scheme is equivalent to bounded coherent cohomology. This is a relative
condition and does not assert perfectness on every fibre. -/

end AlgebraicGeometry.SchemeOverField
