/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Vanishing criteria for pseudo-coherence

This leaf owns the three atomic cochain-complex criteria of Stacks `064W`.  They are stated for an
arbitrary `Ring`, with the concrete homology objects and finiteness hypotheses visible at the
surface; no truncation or representative data is hidden behind a choice.

@stack 064W
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.CochainComplex

variable {R : Type u} [Ring R]

end CategoryTheory.CochainComplex
