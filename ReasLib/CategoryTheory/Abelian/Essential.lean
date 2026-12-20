/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.Subobject

/-!
# Essential subobjects and epimorphisms

In an abelian category a subobject is essential if it has nonzero
intersection with every nonzero subobject of the same object. An
epimorphism is essential if a subobject of its source can have image equal
to the whole target only when it is the whole source. The class
`CategoryTheory.IsEssentialEpi` supplies the ordinary epimorphism instance.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace Subobject

/-- A subobject is essential if it has nonzero intersection with every nonzero
subobject of the same object. -/
def IsEssential {X : 𝒜} (A : Subobject X) : Prop :=
  ∀ B : Subobject X, B ≠ ⊥ → A ⊓ B ≠ ⊥

namespace IsEssential

end IsEssential

end Subobject

/-- An epimorphism is essential if a subobject of its source whose image is the whole
target must itself be the whole source. -/
class IsEssentialEpi {X Y : 𝒜} (f : X ⟶ Y) : Prop where
  epi : Epi f
  eq_top_of_image_eq_top (A : Subobject X) :
    imageSubobject (A.arrow ≫ f) = ⊤ → A = ⊤

namespace IsEssentialEpi

/-- An essential epimorphism is an epimorphism. -/
instance instEpi {X Y : 𝒜} {f : X ⟶ Y} [h : IsEssentialEpi f] : Epi f := h.epi

end IsEssentialEpi

end CategoryTheory
