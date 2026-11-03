/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic
public import ReasLib.LinearAlgebra.Quotient.Map
public import ReasLib.RingTheory.Module.Support.FiniteLength

/-!
# Two-Periodic Complexes on Quotients by Composite Ranges

This file constructs the two-periodic complex induced by two endomorphisms on the quotient by
the range of their composite.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end CategoryTheory.TwoPeriodicEndomorphism
