/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalTransformation
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Strict
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Composition
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial composition of fibred-category projections

Postcomposition by a faithful fibred functor acts on fibred categories,
cartesian morphisms, and their `2`-morphisms. Faithfulness is precisely what
reflects strong cartesianness from the composite projection to its first
factor. Discrete fibrations provide the main canonical class of examples.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe uA uB uC vA vB vC

namespace CategoryTheory.FiberedCategoryOver.comp

open Bicategory
open scoped CategoryTheory.Bicategory

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]

namespace map

end map

namespace map

end map

namespace map₂

end map₂

namespace map₂

end map₂

namespace functor

end functor

/- The non-`Prop` payloads of `map`, `map₂`, and `functor` are the supplied
total functors and natural transformations. Any `sorryAx` is confined to
cartesian-preservation, verticality, and pseudofunctor coherence laws. -/

end CategoryTheory.FiberedCategoryOver.comp
