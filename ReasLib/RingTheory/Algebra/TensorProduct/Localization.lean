/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization transport for tensor-product reducedness

This leaf records the localization step independently of minimal-prime or
characteristic assumptions.  It is the support theorem used whenever a tensor product is
localized in one factor.

@stack 030V
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace Algebra.TensorProduct

end Algebra.TensorProduct
