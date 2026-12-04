/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange

/-!
# Flat modules and relative dualizing base change

This module re-exports Mathlib's basic theory of flat modules together with
the relative dualizing base-change setup. The latter supplies the algebra map
from `B ⊗[R] C'` to `C` induced by the maps from `B` and `C'` to `C`.
-/

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.RelativeDual

universe u

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
