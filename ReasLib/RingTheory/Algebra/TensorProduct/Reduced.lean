/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Injectivity and Reducedness of Tensor Products

This leaf isolates the elementary tensor-product transports used by geometric
reducedness arguments.  The injectivity statements are formulated over a
commutative base semiring with the exact flat tensor factor required; the
reducedness statements retain that generality, while commutation additionally
requires commutative tensor factors.  The intrinsic geometric-reducedness
predicate and its field-base criteria are owned by
`RingTheory.Nilpotent.GeometricallyReduced.TensorProduct`.
-/

@[expose] public section

universe u v w x

open scoped TensorProduct

namespace Algebra.TensorProduct

end Algebra.TensorProduct
