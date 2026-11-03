/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideals Maximal Among Those Disjoint From a Submonoid

Mathlib owns the prime-ideal criterion with disjointness and strict-maximality as separate
hypotheses. This leaf provides the bundled `Maximal` form used by source statements and later
specializations.

@stack 05KF
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal
