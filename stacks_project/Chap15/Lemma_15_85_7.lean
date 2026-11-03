/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ExtAnnihilation.BaseChange
import StacksCheckRecall

/-!
# Scalar extension of two-term Ext annihilation

This file is the source-facing recall for Lemma 15.85.7.

@stack 0G9H
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure

universe u

/- Lemma 15.85.7: the equivalent two-term Ext-annihilation conditions persist after scalar
extension and truncation in degrees `≥ -1`. -/

