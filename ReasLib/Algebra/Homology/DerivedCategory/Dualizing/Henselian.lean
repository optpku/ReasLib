/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FlatExtension
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.Henselian.PairHenselization
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization

/-!
# Dualizing complexes, henselization, and completion

This module re-exports the flat scalar extension setup for dualizing complexes
together with henselizations of ring pairs, henselizations and strict
henselizations of local rings, and Noetherian adic completion. The imports
cover both the local maps arising from henselization and the ideal-adic
completion of a ring.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
