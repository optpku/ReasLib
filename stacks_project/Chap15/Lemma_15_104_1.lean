/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.CoaugmentedResolution
import Mathlib.Algebra.Category.Grp.Abelian
import StacksCheckRecall

/-!
# Lemma 15.104.1

The source statement is the diagonal-acyclicity specialization of the reusable product-total API.

@stack 0H0Q
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

open scoped HomologicalComplex₂

/- Lemma 15.104.1 (0H0Q): for a complex of complexes of abelian groups, if the `p`-th column has
zero homology in degree `-p`, then the associated product total has zero homology in degree `0`.
The owner is stated for an abelian category with exact countable products and this check records the
source specialization `C := AddCommGrpCat`. -/

