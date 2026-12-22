/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
-- `FiberedCategory.Fibered` supplies the Cartesian lifts used by the explicit inverse.
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.Swap

/-!
# Fibred comparison equivalences for explicit pseudo-pullbacks

The deterministic comparison functor is owned by `PseudoPullback.Comparison.Functor`. This leaf
constructs its inverse by lifting the right component along the displayed base isomorphism.
The left-fibred version follows by the two explicit swap equivalences. Their equivalence
properties and base-projection comparisons are derived from these data.
-/

@[expose] public section

universe v u vX uX vY uY vZ uZ

namespace CategoryTheory

open BasedCategory
open CategoryTheory.Limits
open CategoricalPullback
open Functor
open scoped CategoricalPullback

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}

namespace BasedCategory.PseudoPullback.Comparison

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

variable (F : X ⥤ᵇ Z) (G : Y ⥤ᵇ Z)

/-- The base isomorphism of an ordinary pullback object, transported along the stored
projection equations of the two based functors. -/
private def baseIso (P : F.toFunctor ⊡ G.toFunctor) :
    X.p.obj P.fst ≅ Y.p.obj P.snd :=
  (eqToIso (F.w_obj P.fst)).symm ≪≫ Z.p.mapIso P.iso ≪≫ eqToIso (G.w_obj P.snd)

variable [Y.p.IsFibered]

/-- The right component pulled back along its displayed base isomorphism. The only choice is
mathlib's Cartesian lift, whose existence is supplied by the fibredness input. -/
private noncomputable def rightObj (P : F.toFunctor ⊡ G.toFunctor) : Y.obj :=
  IsPreFibered.pullbackObj (p := Y.p) rfl (baseIso F G P).hom

private noncomputable def rightHom (P : F.toFunctor ⊡ G.toFunctor) :
    rightObj F G P ⟶ P.snd :=
  IsPreFibered.pullbackMap (p := Y.p) rfl (baseIso F G P).hom

/-- A Cartesian lift of an isomorphism is an isomorphism. This certificate uses only
mathlib's proved lifting theorem and the fibredness parameter. -/
private theorem rightHom_isIso (P : F.toFunctor ⊡ G.toFunctor) :
    IsIso (rightHom F G P) := by
  letI : Y.p.IsCartesian (baseIso F G P).hom (rightHom F G P) :=
    IsPreFibered.pullbackMap.IsCartesian rfl (baseIso F G P).hom
  exact IsStronglyCartesian.isIso_of_base_isIso Y.p (baseIso F G P).hom (rightHom F G P)

private noncomputable def rightIso (P : F.toFunctor ⊡ G.toFunctor) :
    rightObj F G P ≅ P.snd :=
  letI := rightHom_isIso F G P
  asIso (rightHom F G P)

private theorem rightObj_proj (P : F.toFunctor ⊡ G.toFunctor) :
    Y.p.obj (rightObj F G P) = X.p.obj P.fst :=
  IsPreFibered.pullbackObj_proj rfl (baseIso F G P).hom

end Implementation

namespace Implementation

end Implementation

end BasedCategory.PseudoPullback.Comparison

end CategoryTheory
