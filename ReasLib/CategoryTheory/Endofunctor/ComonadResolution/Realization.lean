/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Simplicial
import Mathlib.Tactic.CrossRefAttribute

/-!
# Realizations of iterated-endofunctor simplicial data

This leaf owns the assumption-minimal realization witness for prescribed positive iterates,
faces, and degeneracies. It also owns stable degree isomorphisms, degree splitting, and the
counit-induced augmentation; no generator code or bundled comonad is required.
-/

@[expose] public section

open Opposite
open CategoryTheory.SimplicialObject
open CategoryTheory.SimplicialObject.Augmentation
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace EndofunctorResolution

/-- A simplicial object realizes the iterated endofunctor construction when its objects, faces,
and degeneracies agree with the explicit positive-iterate formulas. -/
@[stacks 0G5N "iterated-endofunctor realization witness"]
structure Realization {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y) (U : SimplicialObject (C ⥤ C)) : Prop where
  /-- The degree-`n` object is the `(n + 1)`-fold positive iterate. -/
  obj_eq (n : ℕ) : U _⦋n⦌ = Y ⁺⦋n⦌
  /-- The faces insert the counit-like transformation. -/
  δ_eq {n : ℕ} (i : Fin (n + 2)) :
    eqToHom (obj_eq (n + 1)) ≫ IteratedEndofunctor.face d n i =
      U.δ i ≫ eqToHom (obj_eq n)
  /-- The degeneracies insert the comultiplication-like transformation. -/
  σ_eq {n : ℕ} (i : Fin (n + 1)) :
    eqToHom (obj_eq n) ≫ IteratedEndofunctor.degeneracy s n i =
      U.σ i ≫ eqToHom (obj_eq (n + 1))

namespace Realization

/-- The stable isomorphism-valued view of a realization's degree identification. Downstream
constructions should use this owner instead of rebuilding `eqToIso` from `obj_eq`. -/
@[stacks 0G5N "degree isomorphism of an iterated-endofunctor realization"]
def objIso {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
    {U : SimplicialObject (C ⥤ C)} (hU : Realization d s U) (n : ℕ) :
    U _⦋n⦌ ≅ Y ⁺⦋n⦌ :=
  eqToIso (hU.obj_eq n)

/-- Split degree `n + 1` of an iterated-endofunctor realization into the two consecutive
degree blocks selected by `i`. -/
@[stacks 0G5R "factorization of a realization degree"]
def splitIso {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
    {X : SimplicialObject (C ⥤ C)} (hX : Realization d s X)
    (n : ℕ) (i : Fin (n + 1)) :
    X _⦋n + 1⦌ ≅ X _⦋n - i.1⦌ ⋙ X _⦋i.1⦌ :=
  hX.objIso (n + 1) ≪≫
    IteratedEndofunctor.splitIso Y n i ≪≫
    NatIso.hcomp
      (hX.objIso (n - i.1)).symm
      (hX.objIso i.1).symm

end Realization

end EndofunctorResolution

end CategoryTheory
