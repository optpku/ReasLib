/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support

/-!
# Étale-site support of an 𝒪_X-module

The support of an `𝒪_X`-module on an algebraic space is the set of points of `|X|`
at which an étale module stalk is a nonzero object of `ModuleCat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace.Modules

