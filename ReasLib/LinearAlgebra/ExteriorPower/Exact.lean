/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.ExteriorPower.LeftTensor
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact exterior-power sequences

This leaf owns the linear-algebraic exactness statement for the canonical
left-tensor and functorial exterior-power maps.  It is independent of any
particular presentation of a short exact sequence.
-/

@[expose] public section

namespace exteriorPower

universe u v w x

variable {R : Type u} [CommRing R]
variable {M₂ : Type v} [AddCommGroup M₂] [Module R M₂]
variable {M₁ : Type w} [AddCommGroup M₁] [Module R M₁]
variable {M : Type x} [AddCommGroup M] [Module R M]

end exteriorPower
