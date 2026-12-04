/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Scheme modules and principal opens

This module reexports Mathlib's sheaves of modules on schemes and the tilde
construction, which associates a sheaf on an affine spectrum to a module over
its coordinate ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat}

end AlgebraicGeometry.Scheme.Modules
