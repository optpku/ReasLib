/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.RingTheory.Ideal.Prod
public import ReasLib.RingTheory.Algebra.TensorProduct.Prod
public import ReasLib.RingTheory.Kaehler.NoetherDifferent

/-!
# Tensor squares of products and the Noether different

This module re-exports the Noether different and the canonical decomposition of
the tensor square of a product of two algebras into four pairwise tensor products.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

