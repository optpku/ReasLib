/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.FundamentalGroupoid
public import ReasLib.AlgebraicTopology.Groupoid.Covering.Morphisms
public import ReasLib.CategoryTheory.Groupoid.Covering.Connected
public import ReasLib.Topology.Covering.Connected

/-!
# The fundamental groupoid functor on connected coverings

For a fixed base space `B`, `ConnectedCoveringSpace.fundamentalGroupoidFunctor`
sends a connected covering space to the induced connected covering functor
over the fundamental groupoid of `B`. On morphisms, it applies the
fundamental groupoid construction to the map of total spaces, preserving
the commuting triangle over the base.

When the base is locally path connected, this functor is full and faithful.
Every morphism between the induced groupoid coverings comes from a unique
map of the original covering spaces over `B`.

## References

* J. Peter May, *A Concise Course in Algebraic Topology* (1999), Section 3.8.
-/

public section

universe u

open CategoryTheory FundamentalGroupoid

variable {B : Type u} [TopologicalSpace B]

namespace ConnectedCoveringSpace

/-- The fundamental groupoid of the total space of a connected covering space is connected. -/
theorem fundamentalGroupoid_isConnected (X : ConnectedCoveringSpace B) :
    CategoryTheory.IsConnected (FundamentalGroupoid X.obj.left) := by
  infer_instance

/-- A connected covering space over `B`, viewed as a connected covering functor over `Π(B)`. -/
@[expose] noncomputable def toFundamentalGroupoidCovering (X : ConnectedCoveringSpace B) :
    ConnectedCovering (FundamentalGroupoid B) :=
  ⟨GroupoidOver.mk X.isPathConnectedCoveringMap.fundamentalGroupoidMap,
    ⟨X.isPathConnectedCoveringMap.fundamentalGroupoidMap_isCovering,
      fundamentalGroupoid_isConnected X⟩⟩

/-- Applying the fundamental groupoid functor to a map of coverings preserves its commuting
triangle over the base. -/
private theorem fundamentalGroupoidMapHom_comm {X Y : ConnectedCoveringSpace B} (f : X ⟶ Y) :
    FundamentalGroupoid.map (TopCat.Hom.hom f.hom.left) ⋙
      Y.isPathConnectedCoveringMap.fundamentalGroupoidMap =
        X.isPathConnectedCoveringMap.fundamentalGroupoidMap := by
  exact congrArg (fun F ↦ F.toFunctor) <|
    IsPathConnectedCoveringMap.fundamentalGroupoidMapHom_comm
      X.isPathConnectedCoveringMap Y.isPathConnectedCoveringMap f.hom

/-- A morphism of covering spaces over `B` induces a morphism of the associated connected
coverings over `Π(B)`. -/
noncomputable def toFundamentalGroupoidCoveringHom {X Y : ConnectedCoveringSpace B} (f : X ⟶ Y) :
    toFundamentalGroupoidCovering X ⟶ toFundamentalGroupoidCovering Y :=
  ObjectProperty.homMk <|
    GroupoidOver.homMk
      (show (toFundamentalGroupoidCovering X).obj.left ⥤
          (toFundamentalGroupoidCovering Y).obj.left from
        FundamentalGroupoid.map (TopCat.Hom.hom f.hom.left))
      (fundamentalGroupoidMapHom_comm f)

/-- The induced morphism on connected fundamental-groupoid coverings is the identity on identity
maps. -/
-- Proof sketch: `FundamentalGroupoid.map` sends identity continuous maps to identity functors, so
-- the resulting morphism of connected coverings is the identity.
theorem toFundamentalGroupoidCoveringHom_id (X : ConnectedCoveringSpace B) :
    toFundamentalGroupoidCoveringHom (𝟙 X) = 𝟙 (toFundamentalGroupoidCovering X) := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  -- Rewrite the owner-level identity to the literal identity functor on `Π(X)`.
  change FundamentalGroupoid.map (ContinuousMap.id X.obj.left) = 𝟭 (FundamentalGroupoid X.obj.left)
  exact FundamentalGroupoid.map_id (X := X.obj.left)

/-- The induced morphism on connected fundamental-groupoid coverings respects composition. -/
-- Proof sketch: this is functoriality of `FundamentalGroupoid.map`, rewritten in the category `ConnectedCovering (Π(B))`.
theorem toFundamentalGroupoidCoveringHom_comp {X Y Z : ConnectedCoveringSpace B}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    toFundamentalGroupoidCoveringHom (f ≫ g) =
      toFundamentalGroupoidCoveringHom f ≫ toFundamentalGroupoidCoveringHom g := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  -- Rewrite to the raw functoriality statement for `FundamentalGroupoid.map`.
  change
    FundamentalGroupoid.map ((TopCat.Hom.hom g.hom.left).comp (TopCat.Hom.hom f.hom.left)) =
      FundamentalGroupoid.map (TopCat.Hom.hom f.hom.left) ⋙
        FundamentalGroupoid.map (TopCat.Hom.hom g.hom.left)
  exact FundamentalGroupoid.map_comp (TopCat.Hom.hom g.hom.left) (TopCat.Hom.hom f.hom.left)

/-- The functor sending a connected covering space over `B` to its induced connected covering
functor over the fundamental groupoid `Π(B)`. -/
@[expose] noncomputable def fundamentalGroupoidFunctor :
    ConnectedCoveringSpace B ⥤ ConnectedCovering (FundamentalGroupoid B) where
  obj X := toFundamentalGroupoidCovering X
  map {_ _} f := toFundamentalGroupoidCoveringHom f
  map_id X := toFundamentalGroupoidCoveringHom_id X
  map_comp f g := toFundamentalGroupoidCoveringHom_comp f g

/-- The triangle of a connected-covering morphism commutes after bundling its functors in `Cat`. -/
private theorem connectedCoveringHomToOver_comm
    {X Y : ConnectedCovering (FundamentalGroupoid B)} (f : X ⟶ Y) :
    f.hom.left.toCatHom ≫ Y.obj.projection.toCatHom = X.obj.projection.toCatHom := by
  -- The over-category commutativity is already packaged in the connected-covering morphism.
  exact congrArg Functor.toCatHom (GroupoidOver.comm f.hom)

/-- A morphism of connected coverings over `Π(B)` determines a morphism in the slice of `Cat`
over `Π(B)` with the same underlying functor. -/
private noncomputable def connectedCoveringHomToOver
    {X Y : ConnectedCovering (FundamentalGroupoid B)} (f : X ⟶ Y) :
    Over.mk X.obj.projection.toCatHom ⟶ Over.mk Y.obj.projection.toCatHom :=
  Over.homMk f.hom.left.toCatHom (connectedCoveringHomToOver_comm f)

/-- The change to the slice of `Cat` is injective on morphisms of connected coverings. -/
private theorem connectedCoveringHomToOver_injective
    {X Y : ConnectedCovering (FundamentalGroupoid B)} :
    Function.Injective (@connectedCoveringHomToOver B _ X Y) := by
  intro f g h
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  -- Equality in `Over` already identifies the underlying functors of the packaged morphisms.
  exact congrArg (fun k => k.left.toFunctor) h

/-- The induced morphism of connected coverings agrees in the slice of `Cat` with the morphism
induced directly from the underlying map of topological coverings. -/
private theorem homToOver_inducedHom
    {X Y : ConnectedCoveringSpace B} (f : X ⟶ Y) :
    connectedCoveringHomToOver (toFundamentalGroupoidCoveringHom f) =
      IsPathConnectedCoveringMap.toFundamentalGroupoidCoveringHom
        X.isPathConnectedCoveringMap Y.isPathConnectedCoveringMap f.hom := by
  -- Both constructions are the same morphism after forgetting from the full subcategory owner.
  apply Over.OverMorphism.ext
  rfl

/-- Over a locally path-connected base, the induced morphism of fundamental groupoid coverings
determines the original map of connected covering spaces. -/
private theorem toFundamentalGroupoidCoveringHom_injective [LocallyPathConnectedSpace B]
    {X Y : ConnectedCoveringSpace B} :
    Function.Injective (@toFundamentalGroupoidCoveringHom B _ X Y) := by
  intro f g hfg
  let pX : C(X.obj.left, B) := show C(X.obj.left, B) from X.obj.hom.hom
  let pY : C(Y.obj.left, B) := show C(Y.obj.left, B) from Y.obj.hom.hom
  have hpX : IsPathConnectedCoveringMap pX := by
    simpa [pX] using X.isPathConnectedCoveringMap
  have hpY : IsPathConnectedCoveringMap pY := by
    simpa [pY] using Y.isPathConnectedCoveringMap
  have hbij :=
    @IsPathConnectedCoveringMap.toFundamentalGroupoidCoveringHom_bijective
      _ _ _ _ _ _ _ _ (ConnectedCoveringSpace.instPathConnectedSpace X)
      (IsPathConnectedCoveringMap.locallyPathConnectedSpace_totalSpace hpX) hpX hpY
  have hf :
      IsPathConnectedCoveringMap.toFundamentalGroupoidCoveringHom hpX hpY f.hom =
        connectedCoveringHomToOver (toFundamentalGroupoidCoveringHom f) := by
    exact
      (homToOver_inducedHom f).symm
  have hg :
      IsPathConnectedCoveringMap.toFundamentalGroupoidCoveringHom hpX hpY g.hom =
        connectedCoveringHomToOver (toFundamentalGroupoidCoveringHom g) := by
    exact
      (homToOver_inducedHom g).symm
  apply ObjectProperty.hom_ext
  apply hbij.1
  exact hf.trans <| (congrArg connectedCoveringHomToOver hfg).trans hg.symm

/-- Over a locally path-connected base, every morphism between the induced fundamental groupoid
coverings lifts to a morphism of the original connected covering spaces. -/
private theorem toFundamentalGroupoidCoveringHom_surjective [LocallyPathConnectedSpace B]
    {X Y : ConnectedCoveringSpace B} :
    Function.Surjective (@toFundamentalGroupoidCoveringHom B _ X Y) := by
  intro F
  let pX : C(X.obj.left, B) := show C(X.obj.left, B) from X.obj.hom.hom
  let pY : C(Y.obj.left, B) := show C(Y.obj.left, B) from Y.obj.hom.hom
  have hpX : IsPathConnectedCoveringMap pX := by
    simpa [pX] using X.isPathConnectedCoveringMap
  have hpY : IsPathConnectedCoveringMap pY := by
    simpa [pY] using Y.isPathConnectedCoveringMap
  have hbij :=
    @IsPathConnectedCoveringMap.toFundamentalGroupoidCoveringHom_bijective
      _ _ _ _ _ _ _ _ (ConnectedCoveringSpace.instPathConnectedSpace X)
      (IsPathConnectedCoveringMap.locallyPathConnectedSpace_totalSpace hpX) hpX hpY
  let K := connectedCoveringHomToOver F
  rcases hbij.2 K with ⟨h, hh⟩
  have hh' :
      connectedCoveringHomToOver (toFundamentalGroupoidCoveringHom (ObjectProperty.homMk h)) =
        IsPathConnectedCoveringMap.toFundamentalGroupoidCoveringHom hpX hpY h := by
    simpa [pX, pY] using
      homToOver_inducedHom (ObjectProperty.homMk h)
  refine ⟨ObjectProperty.homMk h, ?_⟩
  apply connectedCoveringHomToOver_injective
  exact hh'.trans (hh.trans rfl)

/-- The fundamental groupoid functor on connected coverings is faithful over a locally
path-connected base. -/
instance fundamentalGroupoidFunctor_faithful [LocallyPathConnectedSpace B] :
    (fundamentalGroupoidFunctor :
      ConnectedCoveringSpace B ⥤ ConnectedCovering (FundamentalGroupoid B)).Faithful := by
  -- Package the explicit hom-set injectivity above as categorical faithfulness.
  refine { map_injective := ?_ }
  intro X Y f g hfg
  exact toFundamentalGroupoidCoveringHom_injective (B := B) hfg

/-- The fundamental groupoid functor on connected coverings is full over a locally
path-connected base. -/
instance fundamentalGroupoidFunctor_full [LocallyPathConnectedSpace B] :
    (fundamentalGroupoidFunctor :
      ConnectedCoveringSpace B ⥤ ConnectedCovering (FundamentalGroupoid B)).Full := by
  -- Package the explicit hom-set surjectivity above as categorical fullness.
  refine { map_surjective := ?_ }
  intro X Y F
  exact toFundamentalGroupoidCoveringHom_surjective (B := B) F

end ConnectedCoveringSpace
