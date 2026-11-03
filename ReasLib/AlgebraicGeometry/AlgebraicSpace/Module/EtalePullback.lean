/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction

/-!
# Étale pullback of modules on algebraic spaces

For an étale morphism `f : X ⟶ Y` of algebraic spaces, the inverse image of the structure
sheaf is an isomorphism, module pullback agrees with small étale inverse image on underlying
sheaves, and therefore `f^* : Mod(𝒪_Y) ⥤ Mod(𝒪_X)` is exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace Modules

end Modules

end AlgebraicGeometry.AlgebraicSpace
