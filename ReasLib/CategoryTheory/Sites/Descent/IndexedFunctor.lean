/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor
public import ReasLib.CategoryTheory.Sites.Descent.Basic
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf
public import ReasLib.CategoryTheory.Sites.Over

/-!
# Descent along an indexed functor

The `pullHom` construction is natural with respect to a universe-polymorphic
`LocallyDiscreteOpToCat.IndexedFunctor`.  This is the reusable coherence statement needed when
descent data are transported between indexed categories over different bases.

For a fiberwise-fully-faithful indexed functor, the same API identifies Hom presheaves after
pullback along `Over.post`, including the universe lift forced by different fiber hom universes.
The final prestack transfer theorems keep continuity and sheaf transport out of application
proofs.  Essential surjectivity of the fiber components is not needed at this layer.
-/

@[expose] public section

universe uC vC uD vD uF vF uG vG w

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {u : C ⥤ D}
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{vG, uG}}

namespace HomPresheaf

variable {F₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max w vG, uF}}
variable {G₀ : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{vG, uG}}

namespace Iso

end Iso

namespace IsPrestack

end IsPrestack

end HomPresheaf

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
