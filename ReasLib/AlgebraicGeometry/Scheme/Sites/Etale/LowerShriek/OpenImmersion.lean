/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SupportExcision
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProperSupport

/-!
# Covariance of compact-support étale pushforward along open immersions

For a separated locally finite-type morphism `f : X ⟶ Y` and an open immersion
`j : X' ⟶ X`, there is a canonical injective comparison
`f'_!(F|_{X'}) ⟶ f_! F` of underived compact-support pushforwards, obtained by
unique extension of properly supported sections from `X'_V` to `X_V`.
-/

public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X' X Y : Scheme.{u}} (j : X' ⟶ X) (f : X ⟶ Y) [IsOpenImmersion j]

set_option backward.isDefEq.respectTransparency.types false in
/-- The morphism of small étale sites `X'_V ⟶ X_V` induced by an open immersion
of the source over `Y`. -/
def openImmersionPullback :
    smallEtalePullback (j ≫ f) ⋙ etaleRestriction j ⟶ smallEtalePullback f :=
  MorphismProperty.Over.pullbackMapHomPullback (T := Scheme.{u})
    (P := @AlgebraicGeometry.Etale.{u})
    (Q := (⊤ : MorphismProperty Scheme)) j inferInstance trivial f

variable {X' X Y : Scheme.{u}} (j : X' ⟶ X) (f : X ⟶ Y) [IsOpenImmersion j]
variable [IsSeparated f] [LocallyOfFiniteType f]

set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction along a composite open immersion is the composite of the
site-level restriction functors. -/
def etaleRestrictionCompIso_open {X'' : Scheme.{u}} (j' : X'' ⟶ X')
    [IsOpenImmersion j'] :
    etaleRestriction (j' ≫ j) ≅ etaleRestriction j' ⋙ etaleRestriction j :=
  MorphismProperty.Over.mapComp (T := Scheme.{u})
    (P := @AlgebraicGeometry.Etale.{u}) (Q := (⊤ : MorphismProperty Scheme))
    (inferInstance : Etale j') (inferInstance : Etale j) (j' ≫ j) rfl

end AlgebraicGeometry.Scheme.Etale

end
