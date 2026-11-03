/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.WContractible.Cardinality
import StacksCheckRecall

/-!
# Remark 61.11.4

A cardinality bound on a faithfully flat ind-étale w-contractible extension.
-/

@[expose] public section

universe u v

open scoped Cardinal

/- Remark 61.11.4: if `A` is a commutative ring and `κ` is an infinite cardinal
with `#A ≤ κ`, then there exists a faithfully flat, ind-étale ring map
`f : A →+* D` such that `D` is w-contractible and
`#D ≤ κ ^ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ)))`. -/

/- There exists a faithfully flat ind-étale `A`-algebra whose underlying ring
is w-contractible of cardinality at most
`κ ^ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ)))`. -/

/- Equivalent packaging: there exists a faithfully flat, ind-étale,
w-contractible extension of `A` of cardinality at most
`(#A ⊔ ℵ₀) ^ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (#A ⊔ ℵ₀))))`. -/

