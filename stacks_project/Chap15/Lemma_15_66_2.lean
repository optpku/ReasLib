/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.FilteredColimitExt
import StacksCheckRecall

@[expose] public section

/-!
# Pseudo-coherence through filtered-colimit Ext

Lemma 15.66.2 is owned by the bounded-above filtered-colimit Ext criterion.

@stack 0G8X
-/

open CategoryTheory CategoryTheory.Limits

universe u v

/- These abbreviations name the two owner-level presentations of the source condition. -/
#check @CategoryTheory.DerivedCategory.FilteredColimitExtCriterion

#check @CategoryTheory.DerivedCategory.Minus.FilteredColimitExtCriterion

/- Lemma 15.66.2: for `K ∈ D^-(R)`, the filtered-colimit Ext criterion is
equivalent to `m`-pseudo-coherence. -/

