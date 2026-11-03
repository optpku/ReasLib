/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Scalar

/-!
# Multiplicity of Two-Periodic Scalar Endomorphism Complexes

This file records finite-length and multiplicity results for two-periodic complexes whose
first differential is zero and whose second differential is scalar multiplication.
-/

@[expose] public section

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R]

end CategoryTheory.TwoPeriodicEndomorphism
