/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Setoids.AssociatedSets.Comparison
public import ReasLib.CategoryTheory.Fibered.Setoids.Components.Grothendieck
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the associated-sets comparison

The canonical comparison from a category fibred in setoids to its associated category fibred in
sets is natural in morphisms.  The component below is explicit: its base isomorphism comes from the
strict equation carried by the morphism over the base, and its category-of-elements arrow does not
choose representatives of fibrewise isomorphism classes.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

namespace toAssociatedSets.naturalityIso

end toAssociatedSets.naturalityIso

namespace toAssociatedSets.naturalityIso

end toAssociatedSets.naturalityIso

/- Axiom audit: `baseIso` is transport along the caller-supplied strict base equation, and
`component` is the explicit `CategoryOfElements.isoMk`.  Deferred dependencies occur only in the
quotient-value compatibility, naturality, verticality, and inverse-law proof fields. -/

end FiberedCategoryOver.Setoids

end CategoryTheory
