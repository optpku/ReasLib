/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Data.PNat.Notation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.FinitePresentation.PrimeLocalization

/-!
# Finite presentation for flat graded modules

This leaf owns the weighted-polynomial local criterion and the two global graded flatness
criteria for finite presentation.

@stack 053C
@stack 053D
-/

@[expose] public section

universe u v w

/-- Local instance justification (defeq pin): natural algebra degrees act on integer module
degrees through the standard inclusion `ℕ → ℤ`. -/
local instance : AddAction ℕ ℤ := AddAction.compHom ℤ Int.ofNatHom.toAddMonoidHom

namespace Module.FinitePresentation

end Module.FinitePresentation

namespace Algebra.FinitePresentation

end Algebra.FinitePresentation
