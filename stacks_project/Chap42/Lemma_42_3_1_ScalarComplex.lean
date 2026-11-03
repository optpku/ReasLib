/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Scalar.Multiplicity

universe u v

open CategoryTheory

#check (CategoryTheory.TwoPeriodicEndomorphism.ofZeroScalar :
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] (x : R),
    CategoryTheory.TwoPeriodicEndomorphism (ModuleCat R))

