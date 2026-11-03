/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-above cohomology criteria

This leaf owns the homological form of the bounded-above pseudo-coherence criterion.  The input is
the canonical object of `DerivedCategory.Minus`; no chapter-specific bounded-category alias or
selected derived presentation is part of the public API.

@stack 066B
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [Ring R]

end CategoryTheory.DerivedCategory

end
