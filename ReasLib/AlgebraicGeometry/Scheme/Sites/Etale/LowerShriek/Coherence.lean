/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.BaseChange

/-!
# Composition and base-change setup for étale compact supports

This module reexports the composition isomorphisms for pullback of small
étale objects and ordinary direct image of abelian sheaves, together with
the cartesian-square setup for direct image with compact support. The
local setup records a triple of composable morphisms and a pair of
vertically composable cartesian squares for separated, locally
finite-type morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
variable [IsSeparated f] [LocallyOfFiniteType f]
variable [IsSeparated g] [LocallyOfFiniteType g]

section assoc

variable {T : Scheme.{u}} (h : Z ⟶ T)
variable [IsSeparated h] [LocallyOfFiniteType h]

end assoc

section baseChange_vcomp

variable {X' Y' Z' : Scheme.{u}}
variable (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (a : Z' ⟶ Z) (b : Y' ⟶ Y) (c : X' ⟶ X)
variable (h_upper : IsPullback c f' f b) (h_lower : IsPullback b g' g a)
variable [IsSeparated f'] [LocallyOfFiniteType f']
variable [IsSeparated g'] [LocallyOfFiniteType g']

end baseChange_vcomp

end AlgebraicGeometry.Scheme.Etale

end
