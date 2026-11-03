/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products of geometrically reduced algebras

This leaf owns the intrinsic field-extension criteria for
`Algebra.IsGeometricallyReduced`.  Generic tensor-product transports remain in
`RingTheory.Algebra.TensorProduct.Reduced`; keeping the predicate criteria here
gives consumers a direct geometric-reducedness import without pulling in
unrelated injectivity lemmas.

@stack 030S
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.IsGeometricallyReduced

end Algebra.IsGeometricallyReduced
