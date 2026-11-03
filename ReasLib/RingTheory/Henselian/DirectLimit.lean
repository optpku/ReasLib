/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.DirectLimit.Local
public import ReasLib.RingTheory.Henselian.StrictHenselian

@[expose] public section

/-!
# Henselian properties of directed ring colimits

This leaf owns the canonical closure instances for directed colimits of local commutative rings
and of henselian pairs. The carrier is the existing `Ring.DirectLimit`; no presentation-specific
data or chapter-level construction is exposed here.
@stack 04GI
@stack 0FWT
-/

universe u v

namespace Ring.DirectLimit

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable (R : I → Type u) [∀ i, CommRing (R i)]
variable (φ : ∀ i j, i ≤ j → R i →+* R j)
variable [DirectedSystem R (φ · · ·)]
variable [∀ i j hij, IsLocalHom (φ i j hij)]

local notation "R∞" => Ring.DirectLimit R (fun i j h ↦ φ i j h)

end Ring.DirectLimit

namespace Ring.DirectLimit

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
variable (A : J → Type u) [∀ j, CommRing (A j)]
variable (I : ∀ j, Ideal (A j))
variable (f : ∀ j k, j ≤ k → A j →+* A k)
variable [DirectedSystem A (f · · ·)]

end Ring.DirectLimit
