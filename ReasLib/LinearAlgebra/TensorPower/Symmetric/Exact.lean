/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.TensorPower.Symmetric.LeftTensor
public import ReasLib.LinearAlgebra.TensorPower.Symmetric.Map
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact symmetric-power sequences

This leaf owns the exactness relation between the canonical left-tensor map and
the functorial map on finite symmetric tensor powers.
-/

@[expose] public section

namespace SymmetricPower

universe u v w x

variable {R : Type u} [CommRing R]
variable {M₂ : Type v} [AddCommGroup M₂] [Module R M₂]
variable {M₁ : Type w} [AddCommGroup M₁] [Module R M₁]
variable {M : Type x} [AddCommGroup M] [Module R M]

end SymmetricPower
