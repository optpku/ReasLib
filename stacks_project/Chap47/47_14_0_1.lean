/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.BaseChange
import StacksCheckRecall

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

/- 47.14.0.1: for the tensor-product pushout `A' = R' ⊗[R] A` and Tor-independent
`A` and `R'` over `R`, the canonical trivial-duality base-change morphism is
`RHom_R(A, K) ⊗ᴸ_A A' ⟶ RHom_R'(A', K ⊗ᴸ_R R')` in `D(A')`, functorial in
`K : D(R)`. -/

