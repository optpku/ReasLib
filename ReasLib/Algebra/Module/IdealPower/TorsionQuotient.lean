/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Module.IdealPower.ModuleCat

/-!
# Primary torsion and ideal-power Hom modules

This module re-exports the primary torsion submodule, consisting of elements
annihilated by some power of an ideal, and the Noetherian ring definitions.
It also collects the bundled modules of linear maps from ideal powers and
from their corresponding ring quotients. The modules of maps from ideal
powers form a sequential diagram with transitions given by restriction.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Limits

namespace Ideal

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]
variable (I : Ideal A)

end Ideal
