/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Proper-surjective equalizer criteria on `(Spaces/X)`

A presheaf on the big ph site of an algebraic space is a sheaf exactly when it
satisfies étale descent and the equalizer condition for proper surjective
morphisms. The equalizer is the subtype of sections agreeing under the two
fibre-product projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace
namespace Ph

/-- The type of sections on `V` equalized by the two projections of `V ×_U V`.

This is the canonical target for the restriction map associated with a
singleton cover `f : V ⟶ U`; it does not assume that `f` is proper or
surjective, allowing the construction to be reused for arbitrary arrows.
-/
def equalizer {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : (Over X)ᵒᵖ ⥤ Type v) {U V : Over X} (f : V ⟶ U) : Type v :=
  { s : F.obj (op V) //
      F.map (pullback.fst f f).op s = F.map (pullback.snd f f).op s }

/-- Restriction along `f` satisfies the two equalizer equations. -/
theorem equalizerMap_property {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : (Over X)ᵒᵖ ⥤ Type v) {U V : Over X} (f : V ⟶ U)
    (s : F.obj (op U)) :
    F.map (pullback.fst f f).op (F.map f.op s) =
      F.map (pullback.snd f f).op (F.map f.op s) :=
  by simp only [← F.map_comp_apply, ← op_comp, pullback.condition]

/-- The canonical restriction map into the equalizer associated with `f`. -/
def equalizerMap {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : (Over X)ᵒᵖ ⥤ Type v) {U V : Over X} (f : V ⟶ U) :
    F.obj (op U) → equalizer F f :=
  fun s ↦ ⟨F.map f.op s, equalizerMap_property F f s⟩

namespace Sheaf

end Sheaf

namespace Equalizer

end Equalizer

namespace Sheaf

end Sheaf

end Ph
end AlgebraicGeometry.AlgebraicSpace
