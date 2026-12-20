/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.GeometricallyConnected
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Global sections on the small étale site

Global étale objects, restriction of set-valued sections, and the open locus
where two global sections agree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- The identity object of the small étale site of a scheme. -/
abbrev globalEtale (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk _ (𝟙 X) inferInstance

/-- Base change of the identity étale object along a scheme morphism is isomorphic to
the identity étale object of its domain. -/
def globalEtalePullbackIso {S T : Scheme.{u}} (f : T ⟶ S) :
    (smallEtalePullback f).obj (globalEtale S) ≅ globalEtale T :=
  let e : pullback (𝟙 S) f ≅ T := asIso (pullback.snd (𝟙 S) f)
  MorphismProperty.Over.isoMk e (by
    change pullback.snd (𝟙 S) f = pullback.snd (𝟙 S) f
    rfl)

/-- Restriction of a global section along a scheme morphism, obtained from the
unit of the inverse-image/direct-image adjunction. -/
def restrictGlobalSection {S T : Scheme.{u}} (f : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (σ : F.obj.obj (op (globalEtale S))) :
    (((smallEtalePullback f).sheafPullback (Type (u + 1))
        S.smallEtaleTopology T.smallEtaleTopology).obj F).obj.obj
      (op (globalEtale T)) :=
  (((smallEtalePullback f).sheafPullback (Type (u + 1))
        S.smallEtaleTopology T.smallEtaleTopology).obj F).obj.map
    (op (globalEtalePullbackIso f).inv)
    (((sheafToPresheaf S.smallEtaleTopology (Type (u + 1))).map
        ((smallEtalePullback_sheafAdjunction f (Type (u + 1))).unit.app F)).app
      (op (globalEtale S)) σ)

end AlgebraicGeometry.Scheme.Etale

end
