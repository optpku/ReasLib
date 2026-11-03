/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Extend
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Composition.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial extension along a faithful fibration in groupoids

Extension along a faithful fibration in groupoids `G : B ⥤ C` is functorial on
morphisms and `2`-morphisms of fibred categories over `B`. The ambient action
is inherited from `FiberedCategoryOver.comp.functor`; this module only packages
its strict triangles over `FiberedCategoryOver.ofFunctor G`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe uB vB uC vC

namespace CategoryTheory.FiberedCategoryOver.Slice.Extend

open Bicategory
open scoped CategoryTheory.Bicategory

variable {B : Type uB} {C : Type uC}
variable [Category.{vB} B] [Category.{vC} C]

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

/- The non-`Prop` payloads below are inherited from `comp.map` and
`comp.map₂`; this layer only adds strict-slice packaging. Any `sorryAx` is
confined to triangle and pseudofunctor coherence laws. -/

end CategoryTheory.FiberedCategoryOver.Slice.Extend
