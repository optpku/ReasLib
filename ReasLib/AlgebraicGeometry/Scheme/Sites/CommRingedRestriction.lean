/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackMixedUniverse
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-! # Commutative structure sheaves and inverse images on small scheme sites -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.AssociatedModule
open AlgebraicGeometry.Scheme.SiteRestriction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SiteRestriction

variable {X Y : Scheme.{u}}

/-- Continuous pushforward of commutative-ring sheaves along small étale base change
admits an inverse-image left adjoint. -/
@[instance]
theorem smallEtalePullback_sheafPushforwardContinuous_isRightAdjoint (f : X ⟶ Y) :
    ((smallEtalePullback f).sheafPushforwardContinuous CommRingCat.{u + 1}
      Y.smallEtaleTopology
      X.smallEtaleTopology).IsRightAdjoint :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (smallEtalePullback f) CommRingCat.{u + 1}
    Y.smallEtaleTopology
    X.smallEtaleTopology).isRightAdjoint

end AlgebraicGeometry.Scheme.SiteRestriction
