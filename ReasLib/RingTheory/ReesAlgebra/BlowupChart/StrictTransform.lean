/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
public import ReasLib.RingTheory.FittingIdeal.BaseChange
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization

/-!
# Strict transforms on affine blowup charts

The strict transform is the quotient of the base-changed module by the primary component of the
distinguished chart parameter.  This leaf also owns its Fitting-ideal and local-freeness API.

@stack 053H
@stack 0CZM
@stack 0CZN
@stack 0BBJ
-/

@[expose] public section

open scoped AffineBlowupChart FittingIdeal PrimeSpectrum TensorProduct

noncomputable section

universe u v

namespace AffineBlowupChart

namespace StrictTransform

end StrictTransform

end AffineBlowupChart
