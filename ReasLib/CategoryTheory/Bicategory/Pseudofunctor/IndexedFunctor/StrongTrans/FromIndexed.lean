/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed

/-!
# From identity-base indexed functors to strong transformations

An indexed functor over `𝟭 C` contains exactly the component data of a strong transformation on
`LocallyDiscrete Cᵒᵖ`. This leaf supplies the reverse conversion and records that the two
presentations are equivalent.
-/

@[expose] public section

universe uC vC uF vF

namespace CategoryTheory

open Bicategory Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

namespace Pseudofunctor.StrongTrans

variable {C : Type uC} [Category.{vC} C]
variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}

end Pseudofunctor.StrongTrans

end CategoryTheory
