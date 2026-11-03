/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Setoids.AssociatedSets.Basic
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom
public import ReasLib.CategoryTheory.Fibered.BasedCategory.CategoryOfElements

/-!
# Comparison with associated sets

This leaf owns the explicit comparison from a category fibred in setoids to
the setoid image of its associated category fibred in sets.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite
open CategoryOfElements
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

/- Data audit: the comparison is generated from the explicit tautological fiber-class section by
the neutral category-of-elements construction. `sorryAx` can enter only through naturality,
functor laws, strict-base equations, and owner proofs. -/

/- Axiom audit: both component equivalences are explicit transport or category-of-elements data.
Neither direction chooses a representative of an isomorphism class. -/

/- Proof strategy: unfold the forward function of the transitive equivalence. -/

/- Proof strategy: unfold the inverse function of the transitive equivalence. -/

/- Proof strategy: compose `toSetoids.fiberEquiv.naturality Z.associatedSets f` with
`associatedSets.fiberEquiv.naturality Z f` and reassociate the component isomorphisms. -/

end FiberedCategoryOver.Setoids

end CategoryTheory
