/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FiniteEtaleCompletion
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Depth
public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Dualizing complexes and local ring conditions

This module re-exports dualizing complexes in the derived category of modules together with
the finite étale completion module for punctured spectra. The ring-theoretic imports supply
module depth, Serre's regularity and depth conditions, minimal primes, and Krull dimension.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable (f : maximalIdeal A)

end AlgebraicGeometry.PuncturedSpectrum
