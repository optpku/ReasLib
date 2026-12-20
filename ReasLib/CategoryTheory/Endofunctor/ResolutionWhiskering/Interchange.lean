/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Interchange
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Realization
public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy

/-!
@stack 0G5R

# Interchange homotopy for iterated endofunctor resolutions

Precomposition and postcomposition of augmentation-compatible maps commute up to a canonical
simplicial homotopy. The realization witness supplies the degree splitting needed to define its
components without choosing a particular resolution presentation.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.SimplicialObject
open Opposite
open scoped Simplicial

universe uA uB uC vA vB vC

namespace CategoryTheory

namespace EndofunctorResolution

namespace Realization

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
variable {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
variable {X : SimplicialObject (C ⥤ C)}

namespace interchange

/-- Split a pre/postcomposed realization degree into the two blocks selected by `i`, with the
associators needed for horizontal composition made explicit. -/
@[stacks 0G5R "factorization of a pre/postcomposed realization degree"]
def splitIso
    (hX : EndofunctorResolution.Realization d s X)
    (F : A ⥤ C) (G : C ⥤ B) (n : ℕ) (i : Fin (n + 1)) :
    F ⋙ (X _⦋n + 1⦌ ⋙ G) ≅
      (F ⋙ X _⦋n - i.1⦌) ⋙ (X _⦋i.1⦌ ⋙ G) :=
  Functor.isoWhiskerLeft F
      (Functor.isoWhiskerRight
        (EndofunctorResolution.Realization.splitIso hX n i) G) ≪≫
    Functor.isoWhiskerLeft F
      (Functor.associator (X _⦋n - i.1⦌) (X _⦋i.1⦌) G) ≪≫
    (Functor.associator F (X _⦋n - i.1⦌) (X _⦋i.1⦌ ⋙ G)).symm

end interchange

end Realization

end EndofunctorResolution

end CategoryTheory
