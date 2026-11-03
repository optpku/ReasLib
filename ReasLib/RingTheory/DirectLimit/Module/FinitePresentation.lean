/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely presented modules over ring direct limits

This leaf owns the descent of finitely presented modules and maps along a
directed system of commutative rings.  Stage algebra structures are selected
inside the relevant propositions, because the selected index is mathematical
data and must not become a global instance choice.

@stack 05N7
-/

@[expose] public section

open LinearMap
open TensorProduct.AlgebraTensorModule
open scoped TensorProduct

universe u v x y

noncomputable section

namespace Ring.DirectLimit.Module.FinitePresentation

variable {I : Type u} [Preorder I] [Nonempty I]
variable {R : I → Type v} [∀ i, CommRing (R i)]
variable (f : ∀ i j, i ≤ j → R i →+* R j)

variable [IsDirectedOrder I]
variable [DirectedSystem R (fun i j h ↦ f i j h)]

end Ring.DirectLimit.Module.FinitePresentation
