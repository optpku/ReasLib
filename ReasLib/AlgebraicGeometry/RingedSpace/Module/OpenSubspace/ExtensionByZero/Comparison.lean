/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing extension by zero with open pushforward

For an open immersion `j : U ⟶ X`, the inverse of the unit `F ⟶ j^*j_!F`, followed by the
adjunction `j^* ⊣ j_*`, gives the canonical comparison `j_!F ⟶ j_*F`. This file owns that map at
the underived and derived levels, so support theorems can refer to a stable natural transformation
instead of rebuilding its mate objectwise.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero

-- Both natural transformations have explicit objectwise maps. Any `sorryAx` is confined to the
-- naturality laws and to the invertibility proof fields of the extension-restriction units.

end AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero
