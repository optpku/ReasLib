/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.GeometricRegularity
public import ReasLib.FieldTheory.PBasis.MixedPowerSeries.Properties
public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal fibers of mixed power-series/polynomial rings

@stack 07PR

The generic formal fiber of a completed localization of a mixed power-series/polynomial ring is
geometrically regular over the fraction field.
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace FieldExtension.PBasis.mixedPowerSeriesPolynomialRing

end FieldExtension.PBasis.mixedPowerSeriesPolynomialRing
