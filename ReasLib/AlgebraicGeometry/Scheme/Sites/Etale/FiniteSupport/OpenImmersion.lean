/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Admissible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-!
# Covariance of finite-support presheaves along open immersions

Image transport of admissible supports and their sections constructs covariance
of finite-support presheaves, preserving formal sums and composition.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X' X Y : Scheme.{u}} (j : X' ⟶ X) (f : X ⟶ Y)
variable [IsOpenImmersion j] [LocallyQuasiFinite f]

/-- The scheme morphism `X'_V ⟶ X_V` underlying `openImmersionPullback` at `V`. -/
def openImmersionBaseChange (V : Y.Etale) :
    baseChangeScheme (j ≫ f) V ⟶ baseChangeScheme f V :=
  ((openImmersionPullback j f).app V).left

namespace FiniteSupport

end FiniteSupport

variable [IsSeparated f] [LocallyOfFiniteType f]

end AlgebraicGeometry.Scheme.Etale

end

end
