/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.CategoryTheory.Whiskering

/-!
# Canonical comparisons on small étale ringed sites

Chosen fibre products give identity and composition isomorphisms, rather than
equalities, for the direct and inverse images of module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Small

/-- The fibre-product projection gives the forward identity base comparison. -/
private def ringedBaseIdHom (S : Scheme.{u}) (W : S.Etale) :
    (Scheme.smallEtalePullback (𝟙 S)).obj W ⟶ W :=
  MorphismProperty.Over.homMk (pullback.fst W.hom (𝟙 S))
    (pullback.condition.trans (Category.comp_id _))

/-- The diagonal into the identity fibre product gives the inverse base comparison. -/
private def ringedBaseIdInv (S : Scheme.{u}) (W : S.Etale) :
    W ⟶ (Scheme.smallEtalePullback (𝟙 S)).obj W :=
  MorphismProperty.Over.homMk
    (pullback.lift (𝟙 W.left) W.hom
      ((Category.id_comp W.hom).trans (Category.comp_id W.hom).symm))
    (pullback.lift_snd _ _ _)

end AlgebraicGeometry.Scheme.Etale.Small
