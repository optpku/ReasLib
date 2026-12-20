/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Comma.Over.Map

/-!
# Absolute glueing of sheaves

This module owns the reusable slice-site descent datum underlying Stacks
Project Lemma 7.26.6.  It keeps concrete local sheaves, transition
isomorphisms, their category, and the two comparison functors in one acyclic
ReasLib leaf.  Coherence and descent proofs are intentionally deferred.
-/

@[expose] public section

open Opposite

universe u v w

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- An absolute glueing consists of sheaves on slice sites with coherent pullback transitions. -/
@[stacks 0GWK]
structure AbsoluteGlueing where
  /-- The local sheaf on the slice site over `U`. -/
  obj (U : C) : Sheaf (J.over U) (Type w)
  /-- Pullback along `f` identifies the local sheaf over `U` with that over `V`. -/
  transition {U V : C} (f : V ⟶ U) :
      (J.overMapPullback (Type w) f).obj (obj U) ≅ obj V
  /-- The identity transition agrees with the canonical pullback identity comparison. -/
  transition_id (U : C) :
      transition (𝟙 U) = (J.overMapPullbackId (Type w) U).app (obj U)
  /-- The transitions satisfy the pullback-composition cocycle. -/
  transition_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
      (J.overMapPullbackComp (Type w) g f).app (obj U) ≪≫ transition (g ≫ f) =
        (J.overMapPullback (Type w) g).mapIso (transition f) ≪≫ transition g

namespace AbsoluteGlueing

/-- A morphism of absolute glueings is a local morphism family compatible with transitions. -/
@[stacks 0GWK, ext] structure Hom (F G : AbsoluteGlueing J) where
  /-- The local morphism over `U`. -/
  app (U : C) : F.obj U ⟶ G.obj U
  /-- Compatibility with pullback transitions. -/
  naturality {U V : C} (f : V ⟶ U) :
      CommSq ((J.overMapPullback (Type w) f).map (app U))
        (F.transition f).hom (G.transition f).hom (app V)

namespace Hom

end Hom
end AbsoluteGlueing

namespace AbsoluteGlueing.FromSheaf

end AbsoluteGlueing.FromSheaf

namespace AbsoluteGlueing.ToSheaf.Presheaf

/-- Evaluating a transition at the terminal slice object gives the reconstructed local map. -/
noncomputable def transitionAppTerminal (F : AbsoluteGlueing J) {U V : C}
    (f : V ⟶ U) :
    (F.obj U).1.obj (Opposite.op (Over.mk f)) ⟶
      (F.obj V).1.obj (Opposite.op (Over.mk (𝟙 V))) :=
  (F.obj U).1.map (Over.mapIdentityIso f).hom.op ≫
    (F.transition f).hom.hom.app (Opposite.op (Over.mk (𝟙 V)))

/-- The reconstructed restriction map associated to `f : V ⟶ U`. -/
noncomputable def map (F : AbsoluteGlueing J) {U V : C} (f : V ⟶ U) :
    (F.obj U).1.obj (Opposite.op (Over.mk (𝟙 U))) ⟶
      (F.obj V).1.obj (Opposite.op (Over.mk (𝟙 V))) :=
  (F.obj U).1.map (Over.homMkTerminal f).op ≫
    transitionAppTerminal J F f

end AbsoluteGlueing.ToSheaf.Presheaf

namespace AbsoluteGlueing.ToSheaf.OverIso

/-- The forward local comparison from a slice sheaf to the restriction of its reconstruction. -/
noncomputable def homApp (F : AbsoluteGlueing J) {U : C} (Y : Over U) :
    (F.obj U).1.obj (Opposite.op Y) ⟶
      (F.obj Y.left).1.obj (Opposite.op (Over.mk (𝟙 Y.left))) :=
  (F.obj U).1.map (Over.mkHomIso Y).hom.op ≫
    Presheaf.transitionAppTerminal J F Y.hom

/-- The inverse local comparison from reconstructed restricted sections to the original slice sheaf. -/
noncomputable def invApp (F : AbsoluteGlueing J) {U : C} (Y : Over U) :
    (F.obj Y.left).1.obj (Opposite.op (Over.mk (𝟙 Y.left))) ⟶
      (F.obj U).1.obj (Opposite.op Y) :=
  (F.transition Y.hom).inv.hom.app (Opposite.op (Over.mk (𝟙 Y.left))) ≫
    (F.obj U).1.map (Over.mapIdentityIso Y.hom).inv.op ≫
      (F.obj U).1.map (Over.mkHomIso Y).inv.op

end AbsoluteGlueing.ToSheaf.OverIso

namespace AbsoluteGlueing.ToSheaf.Presheaf

end AbsoluteGlueing.ToSheaf.Presheaf

namespace AbsoluteGlueing.ToSheaf

namespace Presheaf.Hom

end Presheaf.Hom

end AbsoluteGlueing.ToSheaf

namespace AbsoluteGlueing.Reconstruction.Unit

end AbsoluteGlueing.Reconstruction.Unit

namespace AbsoluteGlueing.Reconstruction.Counit

end AbsoluteGlueing.Reconstruction.Counit

namespace AbsoluteGlueing

namespace FromSheaf

end FromSheaf
end AbsoluteGlueing

end CategoryTheory.GrothendieckTopology
