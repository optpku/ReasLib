/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.RestrictedPowerSeries.NaiveCotangent.Homotopy
public import ReasLib.RingTheory.RestrictedPowerSeries.Completion
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent

/-! # Comparison of restricted and ideal-adic naive cotangent complexes -/

@[expose] public section

open Algebra.Extension
open CategoryTheory
open HomotopyCategory
open RestrictedPowerSeries
open TopologicalRing
open TopologicalRing.Ideal

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Restricted

section Comparison

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsAdicRing A]
variable (ι : Type u) (I : Ideal A)

variable {B : Type u} [CommRing B] [Algebra A B]

namespace Presentation

end Presentation

variable [Fintype ι]

end Comparison

section IndependentOfIdeal

variable {A B : Type u}
variable [CommRing A] [TopologicalSpace A]
variable [CommRing B] [TopologicalSpace B] [Algebra A B]
variable {ι ι' : Type u} [Fintype ι] [Fintype ι']

end IndependentOfIdeal

end Algebra.NaiveCotangent.Restricted
