/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic

/-!
# Module categories for spaces-étale augmentations

This module re-exports the module framework for an augmentation of a simplicial algebraic space
on the spaces-étale sites. It also re-exports the abelian category structure for sheaves of
modules on ringed sites and the Grothendieck abelian structure for commutative ring-sheaf
presentations under the sheafification hypotheses.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Simplicial
