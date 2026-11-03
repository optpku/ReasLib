/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.FieldTheory.Separable.TensorSquare

@[expose] public section

/-!
# Lemma 15.105.15

@stack 092P
-/

open scoped TensorProduct

universe u v

/- Lemma 15.105.15, tag `092P`: the source writes the same map as
`Algebra.TensorProduct.lmul' K`; the shared owner uses the equivalent canonical
`Algebra.tensorSquareMultiplication K L` map-level interface. -/

