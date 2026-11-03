/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemePullback

/-!
# Fitting ideals of modules on algebraic spaces

The `i`th Fitting ideal of an `𝒪_X`-module on an algebraic space is the largest
ideal subobject of `𝒪_X` whose sections over affine étale charts recover the
scheme-theoretic Fitting ideals of the pulled-back module.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace fittingIdealSheaf

end fittingIdealSheaf

end AlgebraicGeometry.AlgebraicSpace

