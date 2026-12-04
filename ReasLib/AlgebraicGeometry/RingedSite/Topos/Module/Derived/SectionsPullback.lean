/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Identity
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# Imports for pulling back derived global sections

This module re-exports base change for derived modules on ringed topoi and the
identification of derived restriction of scalars along the identity ring map
with the identity functor. It also imports the single-degree complex functors
into the homotopy category.
-/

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
