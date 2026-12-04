/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.RingTheory.AdicCompletion.Exactness.ShortComplex

/-!
# Short exact sequences and adic completion

This module brings together the APIs for short exact sequences, finitely
presented modules, and exactness of adic completion. Its imports provide the
setting for studying what happens to a short complex of modules when each term
is completed with respect to an ideal.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AdicCompletion.Counterexample

end AdicCompletion.Counterexample
