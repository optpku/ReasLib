/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap49.«49_2_0_1_RelativeDualizingModule»
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

/- 49.2.0.1: for a chosen finite factorization `A → B' → B` of a quasi-finite map of
Noetherian rings, with `Spec B → Spec B'` an open immersion, the relative dualizing module
`omega_{B/A}` is `Module.Dual A B' ⊗[B'] B`. -/

