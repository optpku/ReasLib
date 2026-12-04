/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Adic completion and complete local rings

This module re-exports the algebra of adic completions and the definition of a
complete local ring. For a local ring, this definition requires adic completeness
with respect to its maximal ideal.
-/

@[expose] public section

universe u

open IsLocalRing

namespace AdicCompletion.Counterexample

end AdicCompletion.Counterexample
