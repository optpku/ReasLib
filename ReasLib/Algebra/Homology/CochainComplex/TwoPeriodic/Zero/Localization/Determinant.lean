/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Localization.Determinant
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero.Determinant
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero.Multiplicity
public import ReasLib.RingTheory.Module.Support.LocalDimensionOne

/-!
# Localized determinants of zero-first-differential two-periodic complexes

This file specializes localized determinant units and their orders to the two-periodic complex
associated to a module endomorphism whose first differential is zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end CategoryTheory.TwoPeriodicEndomorphism
