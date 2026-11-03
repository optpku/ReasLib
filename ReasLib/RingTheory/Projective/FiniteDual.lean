/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.RingTheory.Projective.NotLocallyFree

@[expose] public section

namespace PrefixOnes

/-- Left multiplication by an element of `ℕ → ZMod 2`, restricted along the inclusion of
the prefix-ones ideal, as a map into the dual module. -/
def selfToDual :
    (ℕ → ZMod 2) →ₗ[ℕ → ZMod 2] Module.Dual (ℕ → ZMod 2) ideal :=
  LinearMap.lcomp (ℕ → ZMod 2) (ℕ → ZMod 2) (Submodule.subtype ideal) ∘ₗ
    LinearMap.mul (ℕ → ZMod 2) (ℕ → ZMod 2)

end PrefixOnes
