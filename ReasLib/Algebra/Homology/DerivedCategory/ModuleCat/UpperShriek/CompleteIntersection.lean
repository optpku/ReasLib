/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Perfect
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.RingTheory.RingHom.Perfect.CompleteIntersection

/-!
# Upper shriek for local complete intersection maps

This module brings together the upper shriek presentation framework and the
local complete intersection criterion for perfect ring maps. It also re-exports
the comparison of fixed-right derived tensoring with monoidal tensoring and the
characterization of invertible objects by two-sided tensor inverses.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

variable {R A : Type u} [CommRing R] [CommRing A]
  [IsNoetherianRing R] [IsNoetherianRing A]
variable (f : R →+* A) (p : Presentation f)

end CategoryTheory.ModuleCat.UpperShriek.Presentation
