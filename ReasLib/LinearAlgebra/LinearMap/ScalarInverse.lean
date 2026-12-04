/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.ScalarInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Matrices, quotient modules, and ideal operations

This module re-exports the correspondence between matrices and linear maps in
chosen bases, together with submodule quotients. Its public imports also provide
determinants and adjugates, ideal maps and operations, and module annihilators.
-/

@[expose] public section

universe u v w x

namespace LinearMap

end LinearMap
