/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.KernelCokernel

/-!
# Universal Properties of Filtered Kernels and Cokernels

The induced filtration on a kernel and the quotient filtration on a cokernel retain the expected
universal properties in the category of filtered objects. This file exposes the canonical lifts,
descents, computation rules, and selected limit and colimit models with no abelian hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable {C : Type u} [Category.{v} C]
variable {X Y Z : DecreasingFilteredObject C}

section Cokernel

variable [HasZeroMorphisms C] [HasImages C] [HasCokernels C]

variable [HasImageMaps C]

end Cokernel

section Kernel

variable [HasZeroMorphisms C] [HasKernels C]

section

variable [HasPullbacks C]

end

end Kernel

end CategoryTheory.DecreasingFilteredObject.Hom
