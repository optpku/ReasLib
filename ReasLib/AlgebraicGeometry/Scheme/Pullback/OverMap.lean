/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Maps between base changes of schemes

A morphism of schemes over a base induces a morphism between their base changes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Pullback

/-- Base change sends a morphism `X ⟶ Y` over `S` to the induced morphism
`X ×_S S' ⟶ Y ×_S S'`. -/
noncomputable abbrev overMap {S S' X Y : Scheme.{u}}
    (g : S' ⟶ S) (p : Y ⟶ S) (f : X ⟶ Y) :
    (pullback (f ≫ p) g : Scheme) ⟶ pullback p g :=
  ((Over.pullback g).map (Over.homMk f : Over.mk (f ≫ p) ⟶ Over.mk p)).left

/-- The induced morphism between base changes commutes with the projection to
the new base. -/
theorem overMap_comp_snd {S S' X Y : Scheme.{u}}
    (g : S' ⟶ S) (p : Y ⟶ S) (f : X ⟶ Y) :
    overMap g p f ≫ pullback.snd p g = pullback.snd (f ≫ p) g :=
  Over.w ((Over.pullback g).map (Over.homMk f : Over.mk (f ≫ p) ⟶ Over.mk p))

/-- The structure morphism of the base-changed source is locally of finite type
if its original structure morphism is locally of finite type. -/
instance instLocallyOfFiniteTypeOverMapComp {S S' X Y : Scheme.{u}}
    (g : S' ⟶ S) (p : Y ⟶ S) (f : X ⟶ Y) [LocallyOfFiniteType (f ≫ p)] :
    LocallyOfFiniteType (overMap g p f ≫ pullback.snd p g) := by
  rw [overMap_comp_snd]
  infer_instance

end AlgebraicGeometry.Scheme.Pullback
