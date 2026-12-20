/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Explicit descent along a local isomorphism

The output section is the sheaf amalgamation of the images of actual local
preimages. It is not selected from an assertion that an inverse map or an
isomorphism exists. The local restriction and factorization formulas pin the
result independently of local choices.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Presheaf.LocalIsoDescent

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {P U F : Cᵒᵖ ⥤ Type w} (η : P ⟶ U) (g : P ⟶ F)
variable [hηs : Presheaf.IsLocallySurjective J η] [hηi : Presheaf.IsLocallyInjective J η]
variable (hF : Presheaf.IsSheaf J F)

/-- Local preimages are sent through the given morphism, on their actual image sieve. -/
def family {T : Cᵒᵖ} (x : U.obj T) :
    Presieve.FamilyOfElements F (Presheaf.imageSieve η x).arrows :=
  (Presieve.FamilyOfElements.localPreimage η x).map g

include hF hηs hηi

end CategoryTheory.Presheaf.LocalIsoDescent
