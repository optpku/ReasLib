/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Abelian.Essential

/-!
# The quotient map associated to an epimorphism

Given morphisms `f : A ⟶ B` and `g : A ⟶ C` in an abelian category with
`g` epic, quotienting `B` by the image of the composite from the kernel
of `g` makes the resulting map out of `A` vanish on that kernel. The map
therefore descends along `g`. The induced morphism
from `C` to `cokernel (kernel.ι g ≫ f)` is
`CategoryTheory.essentialEpiQuotientDesc`.

## References

* The Stacks Project, Chapter 47.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- The canonical morphism from the target of an epimorphism `g` to the cokernel of
the composite `kernel.ι g ≫ f`. -/
def essentialEpiQuotientDesc {A B C : 𝒜} (f : A ⟶ B) (g : A ⟶ C) [Epi g] :
    C ⟶ cokernel (kernel.ι g ≫ f) :=
  Abelian.epiDesc g (f ≫ cokernel.π (kernel.ι g ≫ f)) (by
    simpa only [Category.assoc] using cokernel.condition (kernel.ι g ≫ f))

namespace Subobject.IsEssential

end Subobject.IsEssential

namespace IsEssentialEpi

end IsEssentialEpi

end CategoryTheory
