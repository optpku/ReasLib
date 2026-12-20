/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Center
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Realization
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Center
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Simplicial
public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy

/-!
@stack 0G5S

# Identity-whiskering homotopy for iterated endofunctor resolutions

A central endomorphism acts on the two sides of an endofunctor-valued simplicial object.  Any
realization of iterated-endofunctor data carries a canonical simplicial homotopy between these
two actions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.SimplicialObject
open Opposite
open scoped Simplicial

universe uC vC

namespace CategoryTheory

namespace EndofunctorResolution

namespace Realization

variable {C : Type uC} [Category.{vC} C]
variable {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
variable {X : SimplicialObject (C ⥤ C)}

namespace whisker

/-- The degreewise component of the canonical homotopy from left to right identity-whiskering.
It duplicates the factor selected by `i` and inserts the central endomorphism between the two
resulting positive-iterate blocks.  The common index in `degeneracy` and `centerAt` incorporates
the reversal between the endpoint convention of the Stacks cylinder family and Mathlib's
directed `Homotopy`. -/
@[stacks 0G5S "component of the identity-whiskering homotopy"]
def component
    (hX : EndofunctorResolution.Realization d s X) (z : CatCenter C)
    {n : ℕ} (i : Fin (n + 1)) :
    X.obj (op ⦋n⦌) ⟶ X.obj (op ⦋n + 1⦌) :=
  (hX.objIso n).hom ≫
    IteratedEndofunctor.degeneracy s n i ≫
    IteratedEndofunctor.centerAt Y z n i ≫
    (hX.objIso (n + 1)).inv

end whisker

end Realization

end EndofunctorResolution

end CategoryTheory
