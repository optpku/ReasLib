/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.BaseScalarComparison

/-!
# Base change for modules on ringed topoi

This module re-exports the comparison infrastructure for changing base rings in derived
categories of modules on ringed topoi. It also exposes the composition isomorphism that
identifies restriction of scalars along a composite ring map with successive restrictions.
-/

@[expose] public section

open CategoryTheory

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

variable {R S : Type w} [CommRing R] [CommRing S]

variable (σ : R →+* S) 

end RingedSite.ToposHom
