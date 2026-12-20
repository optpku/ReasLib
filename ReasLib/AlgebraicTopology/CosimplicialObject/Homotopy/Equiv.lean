/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Relation
public import ReasLib.CategoryTheory.HomRel.Equiv
import Mathlib.Tactic.CrossRefAttribute

/-!
# Product-free cosimplicial homotopy equivalences

Specializes the reusable `HomRel.Equiv` API to the product-free `DeltaOneHomotopic` relation.
The comparison with homotopy equivalences of opposite simplicial objects belongs in a separate
bridge module.  The root relation-level owner supplies the standard multiplicative,
isomorphism-stable, and functorial interfaces.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v u' v'

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]

/-- A product-free cosimplicial homotopy equivalence is an equivalence modulo the `Δ[1]`
homotopy relation.  Its inverse laws are available as `hom_inv_id` and `inv_hom_id`. -/
@[stacks 019N "cosimplicial homotopy equivalence data"]
abbrev HomotopyEquiv (U V : CosimplicialObject C) :=
  HomRel.Equiv (homotopyRel C) U V

variable (C) in
/-- The morphism property obtained by specializing equivalences modulo a relation to
product-free cosimplicial homotopy. -/
@[stacks 019N "cosimplicial homotopy-equivalence property"]
abbrev homotopyEquivalences : MorphismProperty (CosimplicialObject C) :=
  HomRel.equivalences (homotopyRel C)

/-- A morphism of cosimplicial objects is a product-free homotopy equivalence when it is the
forward morphism of a `HomotopyEquiv`. -/
@[stacks 019N "cosimplicial homotopy equivalence criterion"]
abbrev IsHomotopyEquivalence {U V : CosimplicialObject C} (f : U ⟶ V) : Prop :=
  homotopyEquivalences C f

namespace HomotopyEquiv

variable {U V : CosimplicialObject C}

end HomotopyEquiv

namespace IsHomotopyEquivalence

end IsHomotopyEquivalence

end CategoryTheory.CosimplicialObject
