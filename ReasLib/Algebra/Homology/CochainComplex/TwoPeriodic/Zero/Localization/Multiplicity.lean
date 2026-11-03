/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.EulerCharacteristic
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Localization.Multiplicity
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero.Localization.Determinant
public import ReasLib.RingTheory.Module.Support.FiniteLength

/-!
# Multiplicity from localized determinants of module endomorphisms

This file expresses the difference between the cokernel and kernel lengths of a module
endomorphism as a sum of orders of its localized determinant units.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped BigOperators

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end CategoryTheory.TwoPeriodicEndomorphism
