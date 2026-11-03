/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Associated
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Restriction

/-!
# Restriction of pullbacks to the small étale site of an algebraic space

A 1-morphism `f : U.toGroupoids ⟶ X` from an algebraic space yields the composite
functor sending an `𝒪_X`-module `F` to `f^* F` restricted to `U_étale`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U : AlgebraicSpace S} {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
