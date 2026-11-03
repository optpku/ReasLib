/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Pushforward
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cech.ModuleSpectralSequence

/-!
# The relative Čech spectral sequence for module pushforward

The covering simplices compute higher direct images of module sheaves through a
first-quadrant spectral sequence in the module-sheaf category of the final target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X Y : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
