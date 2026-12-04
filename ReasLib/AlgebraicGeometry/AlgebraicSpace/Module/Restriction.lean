/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Modules
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Restriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Module sheaves and continuous functors on small étale sites

This module re-exports sheaves of modules over the structure sheaf of an algebraic space
on its small étale site, whose objects are representably étale scheme charts. It also
re-exports continuous functors of sites and the construction of pushforward for sheaves
of modules along such functors.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

variable {S : Scheme.{u}} {W X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules
