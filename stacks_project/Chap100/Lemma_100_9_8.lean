/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap100.Definition_100_9_1_Immersion
public import stacks_project.Chap100.Lemma_100_9_8_QuotientMap
public import stacks_project.Chap100.Lemma_100_9_8_Restrict
public import stacks_project.Chap94.Theorem_94_17_3
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Immersion
import StacksCheckRecall

/-!
# Immersions of restricted quotient stacks

An invariant locally closed subspace of the object space of a smooth groupoid in
algebraic spaces induces an immersion of the associated quotient stacks. Open and
closed invariant subspaces yield open and closed immersions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/- Lemma 100.9.8 (1): let `G` be a smooth groupoid in algebraic spaces with associated
algebraic stack `[U / R]`. If `Z ⊂ U` is an `R`-invariant locally closed subspace, then
`[Z / R_Z] ⟶ [U / R]` is an immersion of algebraic stacks, where `R_Z` is the restriction
of `R` to `Z`. -/

/- Lemma 100.9.8 (2): if in addition `Z ⊂ U` is open, then `[Z / R_Z] ⟶ [U / R]` is an
open immersion of algebraic stacks. -/

/- Lemma 100.9.8 (3): if in addition `Z ⊂ U` is closed, then `[Z / R_Z] ⟶ [U / R]` is a
closed immersion of algebraic stacks. -/

end AlgebraicGeometry.GroupoidAlgebraicSpace
