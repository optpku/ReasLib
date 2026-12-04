/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.Comparison

/-!
# Base change and comparison for relative dualizing modules

This module collects the base-change and comparison interfaces for relative
duality. Its exports include the canonical algebra map from a tensor product
`B ⊗[R] C'` to an algebra receiving compatible maps from `B` and `C'`, as
well as the induced algebra structure on the target.
-/

@[expose] public section

open AlgebraicGeometry

universe u v

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
