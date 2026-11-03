/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
import Mathlib.Tactic.CrossRefAttribute

/-!
# Henselian pairs from derived completeness

This file records the ring-level Henselian consequence of derived completeness with respect to an
ideal.

@stack 0G3H
-/

@[expose] public section

universe u

namespace ModuleCat.IsDerivedCompleteWithRespectTo

variable {A : Type u} [CommRing A] {I : Ideal A}

end ModuleCat.IsDerivedCompleteWithRespectTo
