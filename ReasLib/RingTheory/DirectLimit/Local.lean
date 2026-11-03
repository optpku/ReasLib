/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Comparison
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local rings and directed ring colimits

This leaf records the local-ring API of a directed colimit of commutative
rings.  The local-ring structure and the locality of the canonical stage maps
are canonical.  Maps into another ring are handled through the universal
property without requiring the target or the direct limit to carry a chosen
local-ring structure.

@stack 00QV
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit

variable {I : Type u} [Preorder I]
variable (R : I → Type v) [∀ i, CommRing (R i)]
variable (rho : ∀ i j, i ≤ j → R i →+* R j)

section LocalSystem

variable [Nonempty I] [IsDirectedOrder I]
variable [DirectedSystem R (fun i j h ↦ rho i j h)]
variable [∀ i, IsLocalRing (R i)] [∀ i j h, IsLocalHom (rho i j h)]

end LocalSystem

section StageMap

variable [IsDirectedOrder I]
variable [DirectedSystem R (fun i j h ↦ rho i j h)]
variable [∀ i j h, IsLocalHom (rho i j h)]

end StageMap

section LiftCompatibility

variable {T : Type w} [CommRing T]
variable (g : ∀ i, R i →+* T)

end LiftCompatibility

section Lift

variable [Nonempty I] [IsDirectedOrder I]
variable {T : Type w} [CommRing T]
variable (g : ∀ i, R i →+* T)

end Lift

end Ring.DirectLimit
