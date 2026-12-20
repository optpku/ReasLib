/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Concrete

/-!
# Coinduced maps of actions

This module records the underlying set-level part of coinduction along a monoid homomorphism.
The bundled `Action`-level functor can be built on top of this owner without making its induced
action an ambient instance.
-/

@[expose] public section

universe u v

namespace CategoryTheory

namespace Action

/-- The left `G`-action on `H` obtained by restricting along `φ : G →* H`.

This is named data rather than a global instance because a raw type `H` can carry other
mathematically relevant `G`-actions. -/
@[reducible]
def restrictionDomainMulAction {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H) :
    MulAction G H :=
  MulAction.compHom H φ

/-- Maps from `H` to a `G`-action `S` equivariant for the left `G`-action on `H` induced by
`φ : G →* H`.

The action equation is expressed using bundled action maps, so this object carries no hidden
ambient action instance on `H`. -/
structure CoinducedMap {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H)
    (S : Action (Type v) G) where
  /-- The underlying function on `H`. -/
  toFun : H → S.V
  /-- Equivariance for the action of `G` on `H` induced by `φ`. -/
  map_action : ∀ (g : G) (h : H), toFun (φ g * h) = S.ρ g (toFun h)

/-- Coinduced maps are used as functions on `H`. -/
instance coinducedMapCoeFun {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H)
    (S : Action (Type v) G) : CoeFun (CoinducedMap φ S) (fun _ ↦ H → S.V) where
  coe := CoinducedMap.toFun

/-- Evaluation at the identity of `H` on maps coinduced along `φ`. -/
def coinducedEvalOne {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H)
    (S : Action (Type v) G) : CoinducedMap φ S → S.V :=
  fun a ↦ a.toFun 1

end Action

end CategoryTheory
