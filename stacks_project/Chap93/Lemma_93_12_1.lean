/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.NilpotentLift
import StacksCheckRecall

/-!
# Flat lifts versus bounded-above derived lifts
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

/- Lemma 93.12.1: for a surjection `A' → A` of commutative rings with nilpotent kernel, a
flat map `A' → P'`, `P := P' ⊗[A'] A`, and an `A`-flat `P`-module `M`, existence of an
`A'`-flat `P'`-module `M'` with `M' ⊗[P'] P ≅ M` is equivalent to existence of
`K' ∈ D⁻(ModuleCat P')` with `K' ⊗[P']^L P ≅ single0 M`. -/

end
