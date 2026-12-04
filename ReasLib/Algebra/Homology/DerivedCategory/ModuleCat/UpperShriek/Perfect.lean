/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Upper shriek for perfect ring maps

This module re-exports finite polynomial presentations for upper shriek and
the derived tensor product under change of rings, which combines derived scalar
extension with tensoring over the target. It also exports the definition of a
perfect ring map as a pseudo-coherent map whose target has finite Tor dimension
over the source.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

variable {R A : Type u} [CommRing R] [CommRing A]
  [IsNoetherianRing R] [IsNoetherianRing A]
variable (f : R →+* A) (p : Presentation f)

end CategoryTheory.ModuleCat.UpperShriek.Presentation
