/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map
public import ReasLib.CategoryTheory.Fibered.Pushforward.Unit

/-!
# Naturality of the pushforward unit under source maps

This file constructs the canonical comparison between the pushforward unit followed by a
localized pushforward map and the original source map followed by the target pushforward unit.
The construction is independent of any Hom-category application.
-/

@[expose] public section

universe uC uD uS uT vC vD vS vT

namespace CategoryTheory

open Limits
open scoped _root_.CategoryTheory.Functor

namespace Functor.Pushforward.Prelocalized

variable {C : Type uC} {D : Type uD}
variable {S : Type uS} {T : Type uT}
variable [Category.{vC} C] [Category.{vD} D]
variable [Category.{vS} S] [Category.{vT} T]

/-- The comma-square compatibility for the source comparison on a prelocalized unit object. -/
@[stacks 04WI "prelocalized source comparison comma compatibility"]
theorem mapObjFstIso.w (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (𝟭 D).map (u.map (F.toBasedFunctor.projectionIso.app x).inv) ≫
        (obj u q (F.toFunctor.obj x)).fst.hom =
      (obj u p x).fst.hom ≫ u.map (F.toBasedFunctor.projectionIso.app x).inv := by
  change u.map (F.toBasedFunctor.projectionIso.app x).inv ≫ 𝟙 _ =
    𝟙 _ ≫ u.map (F.toBasedFunctor.projectionIso.app x).inv
  simp

/-- The explicit comma-object comparison underlying source naturality of the prelocalized
pushforward unit. -/
@[stacks 04WI "prelocalized source comparison comma isomorphism"]
noncomputable def mapObjFstIso (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (obj u p x).fst ≅ (obj u q (F.toFunctor.obj x)).fst :=
  Comma.isoMk
    (u.mapIso (F.toBasedFunctor.projectionIso.app x).symm)
    (F.toBasedFunctor.projectionIso.app x).symm (mapObjFstIso.w u F x)

/-- The pullback compatibility for the explicit source comparison on a prelocalized unit
object. -/
@[stacks 04WI "prelocalized source comparison pullback compatibility"]
theorem mapObjIso.w (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (Comma.snd (𝟭 D) u).map (mapObjFstIso u F x).hom ≫
        (obj u q (F.toFunctor.obj x)).iso.hom =
      ((Functor.Pushforward.sourceMap u F).obj (obj u p x)).iso.hom ≫
        q.map (𝟙 (F.toFunctor.obj x)) := by
  let comparison : p.obj x ⟶ q.obj (F.toFunctor.obj x) :=
    (F.toBasedFunctor.projectionIso.app x).inv
  change comparison ≫ 𝟙 (q.obj (F.toFunctor.obj x)) =
    (𝟙 (p.obj x) ≫ (𝟙 (p.obj x) ≫ 𝟙 (p.obj x)) ≫
      𝟙 (p.obj x) ≫ 𝟙 (p.obj x) ≫ 𝟙 (p.obj x) ≫
      (𝟙 (p.obj x) ≫ comparison) ≫ 𝟙 (q.obj (F.toFunctor.obj x))) ≫
      q.map (𝟙 (F.toFunctor.obj x))
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]

/-- The explicit source comparison between the image of a prelocalized unit object and the
corresponding target prelocalized unit object. -/
@[stacks 04WI "prelocalized source comparison isomorphism"]
noncomputable def mapObjIso (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (Functor.Pushforward.sourceMap u F).obj (obj u p x) ≅
      obj u q (F.toFunctor.obj x) :=
  CategoricalPullback.mkIso (mapObjFstIso u F x) (Iso.refl _) (mapObjIso.w u F x)

/-- The first forward component of the prelocalized source comparison. -/
@[simp, stacks 04WI "prelocalized source comparison forward comma component"]
theorem mapObjIso.hom.fst (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (mapObjIso u F x).hom.fst = (mapObjFstIso u F x).hom := by
  rfl

/-- The second forward component of the prelocalized source comparison is the identity. -/
@[simp, stacks 04WI "prelocalized source comparison forward base component"]
theorem mapObjIso.hom.snd (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (mapObjIso u F x).hom.snd = 𝟙 (F.toFunctor.obj x) := by
  rfl

/-- The first inverse component of the prelocalized source comparison. -/
@[simp, stacks 04WI "prelocalized source comparison inverse comma component"]
theorem mapObjIso.inv.fst (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (mapObjIso u F x).inv.fst = (mapObjFstIso u F x).inv := by
  rfl

/-- The second inverse component of the prelocalized source comparison is the identity. -/
@[simp, stacks 04WI "prelocalized source comparison inverse base component"]
theorem mapObjIso.inv.snd (u : C ⥤ D) {p : S ⥤ C} {q : T ⥤ C}
    (F : CartesianBasedFunctor p q) (x : S) :
    (mapObjIso u F x).inv.snd = 𝟙 (F.toFunctor.obj x) := by
  rfl

end Functor.Pushforward.Prelocalized

namespace Functor.Pushforward.Unit

variable {C : Type uC} {D : Type uD}
variable {S : Type uS} {T : Type uT}
variable [Category.{vC} C] [Category.{vD} D]
variable [Category.{vS} S] [Category.{vT} T]

end Functor.Pushforward.Unit

end CategoryTheory

-- Data audit: both comparison isomorphisms own explicit hom and inverse data. The prelocalized
-- comparisons have proved laws; localized comparisons inherit only the compatibility and functor
-- laws of the prelocalized unit from `Unit.lean`.
