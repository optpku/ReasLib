/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology

/-!
# Small-étale restriction of modules on a groupoid fibration

An object `x` of a category fibred in groupoids over `(Sch/S)_fppf` determines a
functor from the small étale site of `U = p(x)` into the total category, by
cartesian lifts of étale neighborhoods. Pushing an `𝒪_X`-module along the
induced comparison of structure sheaves yields the restriction `x* F|_{U_étale}`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.AssociatedModule
open Functor.IsPreFibered

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The morphism in `Over S` associated to an étale neighborhood of `p(x)`. -/
def etaleOverHom {X : GroupoidsOver S} (x : X.total)
    (V' : SmallStandardTopology.etale.site (X.p.obj x).left) :
    Over.mk (V'.hom ≫ (X.p.obj x).hom) ⟶ X.p.obj x :=
  Over.homMk V'.hom

/-- The morphism in `Over S` associated to a morphism of étale neighborhoods of
`p(x)`. -/
def etaleOverHomMap {X : GroupoidsOver S} {x : X.total}
    {V' W' : SmallStandardTopology.etale.site (X.p.obj x).left} (f : V' ⟶ W') :
    Over.mk (V'.hom ≫ (X.p.obj x).hom) ⟶ Over.mk (W'.hom ≫ (X.p.obj x).hom) :=
  Over.homMk f.left (by
    change f.left ≫ (W'.hom ≫ (X.p.obj x).hom) = V'.hom ≫ (X.p.obj x).hom
    have hf : f.left ≫ W'.hom = V'.hom := by
      simp
    rw [← Category.assoc, hf])

/-- Compatibility of `etaleOverHom` with morphisms of étale neighborhoods. -/
theorem etaleOverHom_comp {X : GroupoidsOver S} {x : X.total}
    {V' W' : SmallStandardTopology.etale.site (X.p.obj x).left} (f : V' ⟶ W') :
    etaleOverHom x V' = etaleOverHomMap f ≫ etaleOverHom x W' :=
  by
    apply Over.OverMorphism.ext
    exact f.w.symm

/-- The morphism between cartesian lifts induced by a map of étale neighborhoods. -/
def smallEtaleToTotalMap {X : GroupoidsOver S} {x : X.total}
    {V' W' : SmallStandardTopology.etale.site (X.p.obj x).left} (f : V' ⟶ W') :
    pullbackObj (p := X.p) rfl (etaleOverHom x V') ⟶
      pullbackObj (p := X.p) rfl (etaleOverHom x W') :=
  Functor.IsStronglyCartesian.map (p := X.p) (etaleOverHom x W')
    (pullbackMap (p := X.p) rfl (etaleOverHom x W'))
    (etaleOverHom_comp f)
    (pullbackMap (p := X.p) rfl (etaleOverHom x V'))

/-- The map between cartesian lifts induced by an identity neighborhood map is an identity. -/
theorem smallEtaleToTotalMap_id {X : GroupoidsOver S} {x : X.total}
    (V' : SmallStandardTopology.etale.site (X.p.obj x).left) :
    smallEtaleToTotalMap (𝟙 V') =
      𝟙 (pullbackObj (p := X.p) rfl (etaleOverHom x V')) :=
  by
    unfold smallEtaleToTotalMap
    have h_id : etaleOverHomMap (𝟙 V') = 𝟙 _ := by
      apply Over.OverMorphism.ext
      rfl
    simp only [h_id, Functor.IsStronglyCartesian.map_self]

/-- The maps between cartesian lifts preserve composition of neighborhood maps. -/
theorem smallEtaleToTotalMap_comp {X : GroupoidsOver S} {x : X.total}
    {V' W' Z' : SmallStandardTopology.etale.site (X.p.obj x).left}
    (f : V' ⟶ W') (g : W' ⟶ Z') :
    smallEtaleToTotalMap (f ≫ g) =
      smallEtaleToTotalMap f ≫ smallEtaleToTotalMap g :=
  by
    have h_comp : etaleOverHomMap (f ≫ g) =
        etaleOverHomMap f ≫ etaleOverHomMap g := by
      apply Over.OverMorphism.ext
      rfl
    unfold smallEtaleToTotalMap
    rw [Functor.IsStronglyCartesian.map_comp_map]
    simp only [h_comp]

/-- The functor from the small étale site of `U = p(x)` to the total category of
`X`, sending an étale neighborhood of `U` to a chosen cartesian lift of `x`. -/
def smallEtaleToTotal {X : GroupoidsOver S} (x : X.total) :
    SmallStandardTopology.etale.site (X.p.obj x).left ⥤ X.total where
  obj V' := pullbackObj (p := X.p) rfl (etaleOverHom x V')
  map f := smallEtaleToTotalMap f
  map_id := smallEtaleToTotalMap_id
  map_comp := smallEtaleToTotalMap_comp

/-- `smallEtaleToTotal x` is objectwise the chosen cartesian pullback of `x`
along the associated `Over S` morphism of an étale neighborhood. -/
theorem smallEtaleToTotal_obj {X : GroupoidsOver S} (x : X.total)
    (V' : SmallStandardTopology.etale.site (X.p.obj x).left) :
    (smallEtaleToTotal x).obj V' =
      pullbackObj (p := X.p) rfl (etaleOverHom x V') :=
  by rfl

/-- The underlying scheme of the cartesian lift of `x` along an étale
neighborhood `V'` is the domain of `V'`. -/
def smallEtaleSchemeProjectionApp {X : GroupoidsOver S} (x : X.total)
    (V' : SmallStandardTopology.etale.site (X.p.obj x).left) :
    (smallEtaleToTotal x ⋙ X.p ⋙ Over.forget S).obj V' ⟶
      (SmallStandardTopology.toOver .etale (X.p.obj x).left ⋙
        Over.forget (X.p.obj x).left).obj V' :=
  eqToHom
    (congrArg (fun U : Over S ↦ U.left)
      (pullbackObj_proj (p := X.p) rfl (etaleOverHom x V')))

/-- The scheme-valued comparison from the image of `smallEtaleToTotal x` under
`p` to the underlying scheme of an étale neighborhood of `U = p(x)`. -/
def smallEtaleSchemeProjection {X : GroupoidsOver S} (x : X.total) :
    smallEtaleToTotal x ⋙ X.p ⋙ Over.forget S ⟶
      SmallStandardTopology.toOver .etale (X.p.obj x).left ⋙
        Over.forget (X.p.obj x).left where
  app := smallEtaleSchemeProjectionApp x
  naturality V' W' f := by
    let : X.p.IsHomLift (etaleOverHomMap (x := x) f)
        (smallEtaleToTotalMap (x := x) f) := by
      unfold smallEtaleToTotalMap
      infer_instance
    have h := IsHomLift.commSq X.p (etaleOverHomMap (x := x) f)
      (smallEtaleToTotalMap (x := x) f)
    change (X.p.map (smallEtaleToTotalMap (x := x) f)).left ≫
        smallEtaleSchemeProjectionApp x W' =
      smallEtaleSchemeProjectionApp x V' ≫ f.left
    have h' := congrArg ((Over.forget S).map) h.w
    simp only [Functor.map_comp, eqToHom_map] at h'
    convert h' using 1
    rfl

end AlgebraicGeometry.GroupoidsOver
