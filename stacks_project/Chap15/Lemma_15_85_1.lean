/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ProjectiveCriterion
import StacksCheckRecall

/-!
# Projectivity and Ext for two-term complexes

Lemma 15.85.1 identifies projectivity of the degree-zero cohomology of a two-term derived
module with degree-one Ext vanishing, including the finite-test Noetherian form.

@stack 0G9C
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped DerivedExt

universe u

/- Lemma 15.85.1 (0G9C), unrestricted module criterion. -/

/- Lemma 15.85.1 (0G9C), finite-module criterion over a Noetherian ring. -/

