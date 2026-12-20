/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.ULift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing directed orders and systems

This leaf transports the order-theoretic part of a directed diagram along an
explicit `OrderIso`.  The isomorphism is an argument rather than an instance:
there can be many presentations of the same index type, and registering all of
them globally would make typeclass search non-deterministic.
-/

@[expose] public section

universe u v w z

namespace OrderIso

variable {I : Type u} {J : Type v} [Preorder I] [Preorder J]

end OrderIso

namespace ULift

variable {I : Type u} [Preorder I]

end ULift

namespace DirectedSystem

variable {I : Type u} {J : Type v} [Preorder I] [Preorder J]
variable {F : I → Type w}

/-- The transition family obtained by pulling a directed system back along an
explicit order isomorphism `e : J ≃o I`. -/
def reindexMap (e : J ≃o I) (f : ∀ i j, i ≤ j → F i → F j) :
    ∀ j k : J, j ≤ k → F (e j) → F (e k) :=
  fun j k h => f (e j) (e k) (e.monotone h)

end DirectedSystem
