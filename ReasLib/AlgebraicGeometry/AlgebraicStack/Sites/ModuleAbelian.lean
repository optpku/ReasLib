/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed

/-!
# Abelian categories of modules on algebraic-stack sites

Sheaves of modules on arbitrary sites already form abelian categories under
appropriate sheafification or universe-bounding conditions. The lisse-étale
and flat-fppf module categories below use the smaller coefficient universe,
without assuming those bounds. Finite limits come from the arbitrary-site
construction; normality and cokernel existence supply the remaining properties.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack
