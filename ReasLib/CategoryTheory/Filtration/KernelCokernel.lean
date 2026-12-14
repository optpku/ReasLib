/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Induced
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Kernels and Cokernels of Filtered Morphisms

This file provides the induced-filtered kernel and quotient-filtered cokernel of a morphism of
filtered objects under precisely the ambient limits, colimits, and image assumptions they use.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable {C : Type u} [Category.{v} C]
variable {A B : DecreasingFilteredObject C}

section Kernel

variable [HasZeroMorphisms C] [HasPullbacks C] [HasKernels C]

/-- The filtered kernel of a morphism, with the filtration induced from its source. -/
noncomputable def kernel (f : A ⟶ B) : DecreasingFilteredObject C :=
  A.subobject (kernelSubobject f.hom)

/-- The canonical inclusion of a filtered kernel into its source. -/
noncomputable def kernelι (f : A ⟶ B) : kernel f ⟶ A :=
  A.subobjectι (kernelSubobject f.hom)

end Kernel

section Cokernel

variable [HasZeroMorphisms C] [HasImages C] [HasCokernels C]

/-- The filtered cokernel of a morphism, with the quotient filtration induced from its target. -/
noncomputable def cokernel (f : A ⟶ B) : DecreasingFilteredObject C :=
  B.pushforward (Limits.cokernel.π f.hom)

/-- The canonical projection from the target to its filtered cokernel. -/
noncomputable def toCokernel (f : A ⟶ B) : B ⟶ cokernel f :=
  B.toPushforward (Limits.cokernel.π f.hom)

end Cokernel

end CategoryTheory.DecreasingFilteredObject.Hom
