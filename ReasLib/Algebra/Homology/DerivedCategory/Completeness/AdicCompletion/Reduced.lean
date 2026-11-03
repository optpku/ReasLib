/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.PowerIntersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic completeness of reduced derived-complete rings

For a finitely generated ideal in a reduced ring, derived completeness of the ring implies ordinary
adic completeness.

@stack 0G5V
-/

@[expose] public section

universe u

namespace ModuleCat.IsDerivedCompleteWithRespectTo

variable {A : Type u} [CommRing A] {I : Ideal A}

end ModuleCat.IsDerivedCompleteWithRespectTo
