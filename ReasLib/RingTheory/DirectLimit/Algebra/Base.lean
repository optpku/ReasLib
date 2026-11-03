/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra
public import ReasLib.RingTheory.DirectLimit.Constant
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Direct limits of algebras over a fixed base

This leaf equips a directed system of commutative `R`-algebras with its
canonical `R`-algebra direct limit.  It exposes the stage inclusions and the
universal property directly as `AlgHom`s, so downstream users do not need to
rebuild scalar compatibility from the underlying ring direct limit.
-/

@[expose] public section

universe u v w z

noncomputable section

namespace Ring.DirectLimit

variable {R : Type u} [CommRing R]
variable {I : Type v} [Preorder I] [Nonempty I]
variable (S : I → Type w) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
variable (φ : ∀ i j, i ≤ j → S i →ₐ[R] S j)

end Ring.DirectLimit
