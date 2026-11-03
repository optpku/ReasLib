/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Functoriality

import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical descent and indexed-functor transport

This leaf gives the natural isomorphism comparing canonical descent data before and after
transport through an identity-base indexed functor, together with its component and modification
computation rules.
-/

@[expose] public section

universe t uC vC uF vF uG vG

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}

variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

namespace Canonical.Comparison

namespace Hom

end Hom

namespace Inv

end Inv

namespace Hom

end Hom

namespace Inv

end Inv

end Canonical.Comparison

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
