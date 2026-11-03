/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.Module
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.Preadditive.CompactObject
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfectness of Finite Graded Projective Complexes

This leaf gives the derived-category consequences of the finite graded
projective predicate from `CochainComplex.FiniteProjective`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u

namespace CochainComplex

variable {R : Type u} [Ring R]

namespace IsFiniteGradedProjective

end IsFiniteGradedProjective

end CochainComplex
