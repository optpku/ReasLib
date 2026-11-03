/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.AbsoluteNoetherianApproximation

/-!
# Relative Noetherian approximation of morphisms of algebraic spaces

A morphism of quasi-compact quasi-separated algebraic spaces over `Spec ℤ` may
be realized as a directed inverse limit of morphisms of quasi-separated
algebraic spaces of finite type over `ℤ`, with affine transition morphisms on
both the source and the target systems.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace RelativeNoetherianApproximation

end RelativeNoetherianApproximation

end AlgebraicGeometry.AlgebraicSpace
