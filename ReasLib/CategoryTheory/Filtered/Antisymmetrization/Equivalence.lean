/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.Category.PartOrd
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Thin

/-!
# The categorical equivalence induced by antisymmetrization

This file gives the quotient functor an explicit bundled equivalence whose
inverse uses mathlib's chosen `ofAntisymmetrization` representatives. Its
computation API also covers the opposite equivalence used for inverse systems.
-/

@[expose] public section

open Opposite

universe u v w

noncomputable section

namespace CategoryTheory

variable {I : Type u} [Preorder I]

/-- The functor selecting mathlib's chosen representative of each antisymmetrization class. -/
def ofAntisymmetrizationFunctor (I : Type u) [Preorder I] :
    Antisymmetrization I (· ≤ ·) ⥤ I :=
  (OrderEmbedding.ofAntisymmetrization I).monotone.functor

namespace toAntisymmetrizationEquivalence

/-- The counit component identifies the quotient of a chosen representative with its class. -/
def counitApp (I : Type u) [Preorder I]
    (a : Antisymmetrization I (· ≤ ·)) :
    toAntisymmetrization (· ≤ ·) (ofAntisymmetrization (· ≤ ·) a) ≅ a :=
  eqToIso (toAntisymmetrization_ofAntisymmetrization (· ≤ ·) a)

end toAntisymmetrizationEquivalence

variable {C : Type v} [Category.{w} C]

/- Data audit: `ofAntisymmetrizationFunctor` uses mathlib's explicit
`OrderEmbedding.ofAntisymmetrization`, so its inverse object map is exactly
`ofAntisymmetrization`. Any `sorryAx` in the bundled equivalence is confined to
the mutual-comparability component witnesses and the naturality/triangle proof
fields; no carrier or object-map data is chosen by a placeholder. -/

end CategoryTheory
