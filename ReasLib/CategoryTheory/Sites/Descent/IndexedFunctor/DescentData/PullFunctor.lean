/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Canonical

import Mathlib.Tactic.CrossRefAttribute

/-!
# Family pullback and indexed-functor transport

This leaf compares transport of descent data through an identity-base indexed functor with
pullback along a map of indexing families.  It includes the resulting coherent square with
canonical descent data.
-/

@[expose] public section

universe t t' uC vC uF vF uG vG

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}

variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

variable {ι' : Type t'} {S' : C} {X' : ι' → C}
variable (f' : ∀ j, X' j ⟶ S')
variable {α : ι' → ι} {p : S' ⟶ S}
variable {p' : ∀ j, X' j ⟶ X (α j)}
variable (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)

namespace PullFunctor.Comparison

namespace Hom

end Hom

namespace Inv

end Inv

namespace Hom

end Hom

namespace Inv

end Inv

end PullFunctor.Comparison

namespace PullFunctor.Coherence.Hom

end PullFunctor.Coherence.Hom

namespace PullFunctor.Coherence.Inv

end PullFunctor.Coherence.Inv

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
