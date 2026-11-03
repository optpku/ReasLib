/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import ReasLib.RingTheory.Sequence.Koszul.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul contraction homotopies

This file owns the canonical left-wedge homotopy showing that multiplication by the value of a
linear form is null-homotopic on its Koszul complex.

@stack 0626
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace KoszulComplex

variable {R : Type u} [CommRing R]
variable {E : Type v} [AddCommGroup E] [Module R E]

end KoszulComplex
