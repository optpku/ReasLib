/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Base
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change along fixed-base direct limits

This leaf owns descent statements for linear maps after base change along a
directed colimit of commutative algebras.  The stage-to-colimit transport is a
named operation, so users do not need to choose a stage algebra structure or
rebuild the iterated-base-change comparison themselves.

@stack 05LI
-/

@[expose] public section

open LinearMap
open TensorProduct.AlgebraTensorModule
open scoped TensorProduct

universe u v w x y z

noncomputable section

namespace Ring.DirectLimit

variable {A : Type u} [CommRing A]
variable {I : Type v} [Preorder I] [Nonempty I]
variable {R : I → Type w} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
variable (f : ∀ i j, i ≤ j → R i →ₐ[A] R j)

namespace BaseChange

end BaseChange

end Ring.DirectLimit
