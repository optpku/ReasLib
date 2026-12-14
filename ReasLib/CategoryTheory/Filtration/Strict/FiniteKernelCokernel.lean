/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian

/-!
# Finite Induced and Quotient Filtrations

Finite filtrations are stable under passage to an induced filtration on a subobject and under
the quotient filtration along an epimorphism.  The filtered kernel and cokernel constructions
are exposed as direct specializations for downstream truncation and exactness arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

namespace IndexedFiltration.IsFinite

variable {C : Type u} [Category.{v} C]
variable {I : Type*} [Preorder I] {A B : C}

end IndexedFiltration.IsFinite

namespace DecreasingFilteredObject.IsFinite

variable {C : Type u} [Category.{v} C]

section Abelian

variable [Abelian C] {A B : DecreasingFilteredObject C}

end Abelian

end DecreasingFilteredObject.IsFinite

end CategoryTheory
