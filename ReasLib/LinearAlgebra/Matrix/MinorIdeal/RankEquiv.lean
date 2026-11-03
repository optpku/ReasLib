/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Operations
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Rank

/-!
# Coordinate Equivalence Invariance of Rank Minor Ideals

This leaf records the invariance of the exterior rank and its associated
rank-minor ideal under changes of finite free coordinates.

@stack 00N1
-/

@[expose] public section

universe u

namespace LinearMap

variable {R : Type u} [CommRing R]

end LinearMap
