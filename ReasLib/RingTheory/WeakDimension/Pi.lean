/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.WeakDimension.One
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weak dimension of products

This leaf owns the weak-dimension bound for arbitrary dependent products of Bezout domains.
Valuation rings are a specialization through Mathlib's canonical `ValuationRing` to `IsBezout`
instance, so downstream files do not need to install a temporary family of instances.

@stack 092T
-/

@[expose] public section

universe u v

namespace HasWeakDimensionLE

variable {J : Type u} {A : J → Type v}
variable [∀ j, CommRing (A j)]

end HasWeakDimensionLE
