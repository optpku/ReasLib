/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Restrict
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Factorization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial restriction along a discrete fibration

Restriction along `G : B ⥤ C` is functorial on strict-slice morphisms and
`2`-morphisms whenever `G` is a discrete fibration. Its public intermediate
based maps isolate the locally induced bicategory representation from
downstream consumers.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe uB uC vB vC

namespace CategoryTheory.FiberedCategoryOver.Slice.Restrict

open Bicategory
open scoped CategoryTheory.Bicategory

variable {B : Type uB} {C : Type uC}
variable [Category.{vB} B] [Category.{vC} C]
variable {G : B ⥤ C} [G.IsDiscreteFibration]

namespace basedMap

end basedMap

namespace basedMap

end basedMap

namespace map

end map

namespace basedMap₂

end basedMap₂

namespace basedMap₂

end basedMap₂

namespace map₂

end map₂

namespace functor

end functor

/- The non-`Prop` payload below is inherited from the supplied strict-slice
morphisms and cells. Any `sorryAx` is confined to compatibility and coherence
proofs. -/

end CategoryTheory.FiberedCategoryOver.Slice.Restrict
