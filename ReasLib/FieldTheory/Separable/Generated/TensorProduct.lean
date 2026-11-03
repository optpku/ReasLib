/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import ReasLib.RingTheory.Algebra.TensorProduct.Reduced
public import ReasLib.FieldTheory.Separable.Generated.Properties
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Reduced tensor products of separable-over extensions

This leaf owns the tensor-product consequence of `Algebra.IsSeparableOver`.
The field-level geometric-reducedness bridge is kept in
`Generated.GeometricallyReduced`, so consumers that only need the field
predicate do not import tensor-product support accidentally.

@stack 030U
-/

open scoped TensorProduct

namespace Algebra.IsSeparableOver

universe u v w

variable {k : Type u} {K : Type v} {S : Type w}
variable [Field k] [Field K] [CommRing S] [Algebra k K] [Algebra k S]

end Algebra.IsSeparableOver
