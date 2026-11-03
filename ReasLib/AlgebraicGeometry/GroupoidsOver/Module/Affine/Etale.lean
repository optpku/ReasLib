/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.SmallEtale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Affine.Sheafification

/-!
# Affine étale restriction of modules on `𝒳_affine`

An object `x` of `𝒳_affine` determines a functor from the small affine étale
site of `U = p(x)` into `𝒳_affine`, by cartesian lifts of affine étale
neighbourhoods. Pushing an `𝒪`-module on `𝒳_affine` along the induced
comparison of structure sheaves yields the restriction
`x* F|_{U_affine,étale}`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Functor
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
