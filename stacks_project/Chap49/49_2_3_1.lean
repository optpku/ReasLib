/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

/- 49.2.3.1: for a base change `A → A₁` with `B₁` the base change of `B`, and
compatible chosen finite models `B'` and `B₁'`, there is a base-change map
`ω_{B/A} ⟶ ω_{B₁/A₁}`. -/

