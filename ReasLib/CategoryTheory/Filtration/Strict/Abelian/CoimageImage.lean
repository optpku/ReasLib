/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.KernelCokernel
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Basic

/-!
# Coimages and Images of Filtered Morphisms

This file provides the abelian coimage-image part of the canonical factorization of a morphism
between filtered objects. The induced-filtered kernel and quotient-filtered cokernel themselves
live in `ReasLib.CategoryTheory.Filtration.KernelCokernel`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable [Abelian C]
variable {A B : DecreasingFilteredObject C}

namespace CoimageImageComparison

end CoimageImageComparison

end DecreasingFilteredObject.Hom

end CategoryTheory
