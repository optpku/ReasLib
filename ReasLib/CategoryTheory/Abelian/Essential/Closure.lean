/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Essential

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
