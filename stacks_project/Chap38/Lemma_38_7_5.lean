/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.UniversallyInjective.Quotient
import StacksCheckRecall

@[expose] public section

universe u v w z

/- Lemma 38.7.5: over a commutative local ring, a linear map from a projective module
to a flat module is universally injective if its reduction modulo the maximal ideal is
injective. -/

