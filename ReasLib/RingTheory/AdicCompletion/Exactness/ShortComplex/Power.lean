/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.CompleteTarget
public import ReasLib.RingTheory.AdicCompletion.Exactness.ShortComplex

/-!
# Exactness after completion with a complete target

@stack 0BNG

The target-side maps are expressed through the canonical `mapToComplete` and
`mapToPowSmulTopEqBot` owners.  The reusable complete-target theorem and its
power-annihilated source specialization live together without exposing a local
completeness instance to consumers.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace AdicCompletion

variable {R : Type u} [CommRing R] (I : Ideal R)
variable {M N Q : Type v}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q]

end AdicCompletion
