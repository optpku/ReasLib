/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero.Acyclic
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant.Swap
public import ReasLib.Algebra.Module.End.FiniteLength

/-!
# Determinants of Two-Periodic Complexes with One Zero Differential

This file computes the determinant of an acyclic finite-length two-periodic endomorphism complex
when one differential is zero and the other is an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R] [IsLocalRing R]

end CategoryTheory.TwoPeriodicEndomorphism
