/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SchemeComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.RingedComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Small étale modules on represented schemes -/

@[expose] public section

set_option backward.privateInPublic true
set_option maxHeartbeats 1600000

open CategoryTheory Opposite Functor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SchemeEtaleModules

variable {S : Scheme.{u}} (U : Over S)

/-- The structure map of a represented étale chart, recovered by Yoneda. -/
def chartHom (A : smallEtaleSite (ofOver U)) : A.left ⟶ U :=
  ofOverPreimage A.hom

variable {U} {V : Over S}

open DerivedQCoh.SchemeRestriction CategoryTheory.Limits

end AlgebraicGeometry.AlgebraicSpace.SchemeEtaleModules
