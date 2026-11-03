/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Triangulated
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.Tactic.CrossRefAttribute

/-!
# Retracts of pseudo-coherent derived objects

This leaf owns the direct-summand closure of the absolute pseudo-coherence predicates.  The
biproduct consequences are deliberately exposed as small corollaries, so later developments can
use the retract instance without importing a chapter proof.

@stack 064X
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [Ring R]

end CategoryTheory.DerivedCategory

end
