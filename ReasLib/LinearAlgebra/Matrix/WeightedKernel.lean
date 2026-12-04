/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Matrix representations of linear maps and symmetry

This module re-exports Mathlib's correspondence between matrices and linear maps
in chosen finite bases, together with the basic theory of symmetric matrices.
It also makes the real numbers available as a coefficient type.
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

end Matrix
