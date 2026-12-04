/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FiniteEtalePurity
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Finite étale purity and principal quotients

This module re-exports the purity conditions for finite étale covers and the
depth and dimension hypotheses on the complement of a principal closed subset.
It also exposes local cohomology, regular elements, and adic completion for
studying extension of covers from the punctured spectrum of a principal quotient.
-/

@[expose] public section

open CategoryTheory
open IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable (f : maximalIdeal A)

end AlgebraicGeometry.PuncturedSpectrum
