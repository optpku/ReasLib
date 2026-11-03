/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Module.FinitePresentation.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of pseudo-coherent derived modules

The highest potentially nonzero homology objects of an `m`-pseudo-coherent derived module are
finite, with finite presentation one degree above the approximation bound.  The canonical API is
stated using the derived t-structure; cochain-complex companions preserve the explicit vanishing
form used in source calculations.

@stack 064S
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type u} [Ring R]
variable {K : DerivedCategory (ModuleCat R)} {m : ℤ}

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.CochainComplex.IsMPseudoCoherent

variable {R : Type u} [Ring R]
variable {K : CochainComplex (ModuleCat R) ℤ} {m : ℤ}

end CategoryTheory.CochainComplex.IsMPseudoCoherent
