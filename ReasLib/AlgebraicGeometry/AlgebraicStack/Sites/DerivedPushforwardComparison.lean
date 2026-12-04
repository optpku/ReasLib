/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedPushforward
public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-!
# Derived pushforward and base change for algebraic stack sites

This module re-exports the site machinery for derived pushforward of abelian sheaves
and sheaves of modules, including the existence of pointwise right Kan extensions for
abelian presheaves on categories fibred in groupoids under a coefficient universe bound.
It also re-exports the construction of base-change maps as mates under adjunctions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GroupoidsOver
open RingedSite.Cocontinuous RingedSite.Hom
open scoped Bicategory

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

variable [UnivLE.{u + 1, z}]

end AlgebraicGeometry.AlgebraicStack
