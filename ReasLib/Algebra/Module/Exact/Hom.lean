/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness Detected by Linear Hom

The two criteria below package the covariant and contravariant left-exactness
tests for a pair of composable linear maps.  They are stated over an arbitrary
ring by viewing the induced Hom maps as `ℤ`-linear maps.

@stack 0582
-/

@[expose] public section

universe uR u1 u2 u3 u4 u5

namespace LinearMap

variable {R : Type uR} [Ring R]
variable {M1 : Type u1} {M2 : Type u2} {M3 : Type u3}
variable [AddCommGroup M1] [AddCommGroup M2] [AddCommGroup M3]
variable [Module R M1] [Module R M2] [Module R M3]

end LinearMap
