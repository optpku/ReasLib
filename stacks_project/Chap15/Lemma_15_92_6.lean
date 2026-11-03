/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Category
import StacksCheckRecall

/-!
# Lemma 15.92.6: derived-complete objects

@stack 091U

The weak-Serre instance and the cohomology-in comparison are shared infrastructure.  This chapter
file is deliberately a tagged recall surface; downstream files should import the ReasLib owner
directly when they need the APIs.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.92.6 (Stacks `091U`) (1): derived-complete modules form a weak Serre subcategory. -/

/- Lemma 15.92.6 (Stacks `091U`) (2): the derived-complete derived objects are the full
subcategory whose cohomology modules are derived complete. -/

end
