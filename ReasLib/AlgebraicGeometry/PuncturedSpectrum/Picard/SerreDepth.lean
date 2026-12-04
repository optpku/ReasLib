/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.CanonicalExistence
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Order.WithBotTop

/-!
# Serre conditions and Picard groups of punctured spectra

This module re-exports punctured spectra and pullback on Picard groups, together with
Serre's conditions on regularity and depth at prime localizations. Its other algebraic
imports include dualizing complexes, local cohomology, adic completion, and minimal primes.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

end AlgebraicGeometry.PuncturedSpectrum
