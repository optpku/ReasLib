/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.FieldTheory.PurelyInseparable.OnePthRoot
public import ReasLib.FieldTheory.Separable.Generated.Frobenius

/-!
# Separability and the first Frobenius-root extension

This leaf owns the reusable field-extension criteria in characteristic `p`.
The coordinate-level tensor arguments used to prove them belong to the
source-facing chapter; only their mathematical interfaces are exported here.

@stack 030W
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.IsSeparableOver

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

namespace OnePthRoot

end OnePthRoot

end Algebra.IsSeparableOver
