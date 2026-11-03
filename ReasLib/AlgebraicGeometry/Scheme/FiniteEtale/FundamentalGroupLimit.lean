/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Conj
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.DirectedLimit
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor
open AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

namespace AlgebraicGeometry.Scheme

/-- The upper tail of a preordered index set starting at a specified index. -/
abbrev connectedTail (I : Type u) [Preorder I] (i₀ : I) :=
  { i : I // i₀ ≤ i }

/-- The scheme transition morphism induced by an arrow between indices in an upper tail. -/
def connectedTailSchemeHom {I : Type u} [Preorder I] (D : OrderDual I ⥤ Scheme.{u})
    {i₀ : I} {i j : OrderDual (connectedTail I i₀)} (arrow : i ⟶ j) :
    D.obj (OrderDual.toDual i.1) ⟶ D.obj (OrderDual.toDual j.1) :=
  D.map (homOfLE (leOfHom arrow))

end AlgebraicGeometry.Scheme
