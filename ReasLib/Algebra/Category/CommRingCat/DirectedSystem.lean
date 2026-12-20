/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Directed systems of commutative rings

For a family of commutative rings indexed by a preorder,
`CommRingCat.IsCompatibleSystem` requires the transition maps along
`i ≤ j ≤ k` to compose to the transition map from `i` to `k`. Transitions
from an index to itself are idempotent and may differ from the identity.

For a compatible system over a nonempty directed preorder,
`CommRingCat.directLimit` bundles Mathlib's `Ring.DirectLimit` as an object of
`CommRingCat`. The construction identifies each element with its image under
every transition map out of its component.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace CommRingCat

/-- Transition morphisms between a preorder-indexed family of commutative rings are
compatible when successive transitions compose to the corresponding direct transition,
without requiring self-transitions to be identities. -/
def IsCompatibleSystem {I : Type u} [Preorder I] (rings : I → CommRingCat.{v})
    (transition : ∀ {i j : I}, i ≤ j → (rings i ⟶ rings j)) : Prop :=
  ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
    transition hij ≫ transition hjk = transition (hij.trans hjk)

/-- The colimit of a composition-compatible system of commutative rings over a nonempty
directed preorder is the bundled ring given by `Ring.DirectLimit`. -/
noncomputable def directLimit {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (rings : I → CommRingCat.{v})
    (transition : ∀ {i j : I}, i ≤ j → (rings i ⟶ rings j))
    (compatibility : CommRingCat.IsCompatibleSystem rings transition) : CommRingCat.{max u v} :=
  CommRingCat.of (Ring.DirectLimit (fun i => rings i) (fun _ _ inequality => transition inequality))

end CommRingCat
