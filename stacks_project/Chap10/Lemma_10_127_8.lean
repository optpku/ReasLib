/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.BaseChange.FinitePresentation.Isomorphism
public import ReasLib.RingTheory.DirectLimit.Algebra.Tensor
public import ReasLib.RingTheory.DirectLimit.Comparison

@[expose] public section

/-!
# Finite-presentation descent along a directed colimit

@stack 05N9

The canonical tensor and finite-presentation descent primitives live in
`Ring.DirectLimit`.  This file retains the three source-facing algebra
statements for a chosen identification of a ring direct limit with `R`.
-/

open scoped TensorProduct

universe u v w

noncomputable section

section

variable {R : Type u} [CommRing R]
variable {Λ : Type v} [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
variable (RStage : Λ → Type u) [∀ i, CommRing (RStage i)]
variable (map : ∀ i j, i ≤ j → RStage i →+* RStage j)
variable [DirectedSystem RStage (fun i j h ↦ map i j h)]
variable (colimitIso : Ring.DirectLimit RStage (fun i j h ↦ map i j h) ≃+* R)

end
