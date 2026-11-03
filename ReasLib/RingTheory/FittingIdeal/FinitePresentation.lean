/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.RingTheory.FittingIdeal.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fitting ideals of finitely presented modules

Finite presentations make every intrinsic Fitting ideal finitely generated.
This property is separated from the definition of intrinsic Fitting ideals so
consumers that only need finite modules do not acquire a presentation
hypothesis.
-/

@[expose] public section

universe u v

namespace Module.FinitePresentation

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.FinitePresentation
