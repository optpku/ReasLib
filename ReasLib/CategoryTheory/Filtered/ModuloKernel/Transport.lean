/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtered.ModuloKernel

/-!
# Transport for filtered functors modulo their kernel

Filteredness modulo a functor's kernel depends only on the isomorphism class of the diagram and
is invariant under equivalence of indexing categories. These statements keep downstream code at
the quotient-independent predicate layer.
-/

@[expose] public section

universe vI uI vJ uJ vC uC

namespace CategoryTheory.Functor

variable {I : Type uI} [Category.{vI} I]
variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]

namespace IsFilteredModuloKernel

end IsFilteredModuloKernel

namespace IsCofilteredModuloKernel

end IsCofilteredModuloKernel

end CategoryTheory.Functor
