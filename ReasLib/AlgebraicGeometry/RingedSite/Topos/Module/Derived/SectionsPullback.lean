/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Identity
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

variable {R S : Type w} [CommRing R] [CommRing S]

variable (σ : R →+* S) 

end RingedSite.ToposHom
