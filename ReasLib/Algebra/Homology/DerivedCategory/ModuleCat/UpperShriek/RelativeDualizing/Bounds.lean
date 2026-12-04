/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.FiberDimension
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization
public import ReasLib.RingTheory.LocalRing.ResidueField.Transcendence

/-!
# Dimension and depth imports for relative dualizing complexes

This module re-exports the upper shriek fiber dimension setup together with
Cohen–Macaulay modules and Serre's conditions on rings and modules. Its imports
also cover localization at minimal primes and the transcendence degree of the
residue-field extension attached to a prime lying over another prime.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

end CategoryTheory.ModuleCat.UpperShriek.Presentation
