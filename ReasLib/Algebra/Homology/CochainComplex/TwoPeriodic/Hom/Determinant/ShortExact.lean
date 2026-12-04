/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Hom
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.ThreeByThree

/-!
# Morphisms and determinants of two-periodic complexes

This module re-exports morphisms of two-periodic endomorphism complexes, given
by maps commuting with both differentials. It also re-exports the canonical
sequences relating the ranges of the two differentials to the underlying module
and the determinant-line machinery for short exact sequences of finite-length
modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R]

end CategoryTheory.TwoPeriodicEndomorphism.Hom
