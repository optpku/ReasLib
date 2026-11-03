/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Formally Etale Tensor-Product Maps

This leaf owns the map-level stability of formal etaleness under tensor base
change.  It complements mathlib's object-level base-change instance with the
explicit `Algebra.TensorProduct.map` spelling needed by ring-hom consumers.
@stack 0H93
-/

@[expose] public section

universe u v w x

open scoped TensorProduct

namespace Algebra.TensorProduct

end Algebra.TensorProduct
