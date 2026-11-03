/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.RingTheory.AdicCompletion.Congruence
public import ReasLib.RingTheory.AdicCompletion.LocalMap

@[expose] public section

/-!
# Etale Artin approximations of scheme morphisms

This module bundles an elementary etale neighborhood with a morphism whose
map on the completed local ring agrees with a prescribed formal map to a
specified order.
-/

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry

namespace ArtinApproximation

variable {S X Y : Scheme.{u}} {pX : X ⟶ S} {pY : Y ⟶ S} {x : X} {y : Y}
variable {φ : Y.presheaf.stalk y →+*
  AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)}
variable {N : ℕ}

end ArtinApproximation

end AlgebraicGeometry
