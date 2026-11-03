/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.FlatLocal
import StacksCheckRecall

@[expose] public section

open IsLocalRing
open scoped TensorProduct TensorProduct.Right

universe u v w

/- Lemma 47.26.3: Let `A → B` be a flat local homomorphism of Noetherian local rings
such that the maximal ideal of `B` is extended from `A`. Scalar extension to `B` of an
injective hull of `ResidueField A` is an injective hull of `ResidueField B`. -/

