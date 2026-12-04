/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Koszul.Regularity

/-!
# Imports for counterexamples about regular sequences

This module re-exports the theory of regular and weakly regular sequences and the
Koszul homology criteria used to formulate other notions of regularity. It also
makes available results on flat modules, ideal quotients, and maximal ideals of local rings.
-/

@[expose] public section

universe u

open IsLocalRing

namespace RingTheory.Sequence

end RingTheory.Sequence
