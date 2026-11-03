/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.LocalIsoDescent

/-!
# Descent of a map constant on the fibres of a locally surjective map

Unlike a local isomorphism, a quotient map need not be locally injective. A supplied map
constant on its fibres still descends to a sheaf: send its actual local preimages through
the given map and amalgamate that family. The family is the same native local-preimage
family used by `LocalIsoDescent`; only its compatibility hypothesis changes.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Presheaf.LocalSectionDescent

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {P U F : Cᵒᵖ ⥤ Type w} (η : P ⟶ U) (g : P ⟶ F)
variable [hη : Presheaf.IsLocallySurjective J η]
variable (hF : Presheaf.IsSheaf J F)
variable (hfibre : ∀ (T : Cᵒᵖ) (x y : P.obj T),
  η.app T x = η.app T y → g.app T x = g.app T y)

end CategoryTheory.Presheaf.LocalSectionDescent
