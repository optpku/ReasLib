/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.FiberwiseEquivalence
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom-presheaf maps of universe-polymorphic cartesian functors

A cartesian based functor between fibred projections acts on their canonical Hom-presheaves.
When the two total categories have different morphism universes, the two presheaves are compared
after the minimal common `ULift` of their values.

The `Explicit` namespace is the choice-free owner: it takes source and target cleavages as data.
The `Chosen` namespace specializes this construction to `Functor.Cleavage.ofIsFibered`.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

namespace CartesianBasedFunctor.HomPresheaf.Explicit

section MapImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end MapImplementation

namespace map

end map

end CartesianBasedFunctor.HomPresheaf.Explicit

namespace CartesianBasedFunctor.HomPresheaf.Chosen

variable [p₁.IsFibered] [p₂.IsFibered]

namespace map

end map

end CartesianBasedFunctor.HomPresheaf.Chosen

end CategoryTheory

/- Axiom audit: the private construction-level component owns the explicit function on lifted Hom
sections. Any `sorryAx` in `Explicit.map` or `Chosen.map` is confined to naturality and to
proof-valued cartesian/coherence fields inherited by the canonical reindexing comparisons. -/
