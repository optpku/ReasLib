/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange

/-!
# Base change for relative dualizing modules and flatness

This module re-exports the relative dualizing module construction and the
canonical algebra map from the base change of a finite model to its open
subalgebra. It also makes the basic theory of flat modules available for
studying these constructions under base change.
-/

@[expose] public section

open AlgebraicGeometry
open scoped Algebra TensorProduct

universe u v

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
