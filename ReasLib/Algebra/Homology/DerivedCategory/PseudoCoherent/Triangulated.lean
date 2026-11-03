/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangles of pseudo-coherent derived modules

For a fixed degree, pseudo-coherence has the shifted two-out-of-three behavior expected from
bounded finite-free approximations.  The API is attached to the canonical
`DerivedCategory.IsMPseudoCoherent` predicate, independently of the proof model used to establish
the approximation theorem.

@stack 064R
-/

@[expose] public section

noncomputable section

open CategoryTheory ObjectProperty Pretriangulated

universe u

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type u} [Ring R]

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type u} [Ring R]

end CategoryTheory.DerivedCategory.IsPseudoCoherent
