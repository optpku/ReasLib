/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.LinearLift.NatTrans
import StacksCheckRecall

/-!
# Lemma 90.11.5

A morphism of finite-product-preserving functors from finitely generated
`R`-modules to types, each sending `0` to a singleton, induces a morphism of
the associated `R`-linear lifts, given on underlying maps by the original
components.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject
open Functor

universe u v

variable {R : Type u} [CommRing R]

namespace FGModuleCat

/- Lemma 90.11.5: a morphism `t` of functors `L₁, L₂ : FGModuleCat R ⥤ Type`
that send `0` to a singleton and preserve finite products induces a morphism
`linearLiftNatTrans t` of the `R`-linear lifts from Lemma 90.11.4, with
`(linearLiftNatTrans t).app M x = t.app M x`; equivalently, `t.app M` is an
`R`-module map. -/

end FGModuleCat
