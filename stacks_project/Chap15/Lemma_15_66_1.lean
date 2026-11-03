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
# Filtered colimits of derived Ext

Lemma 15.66.1 is owned by the reusable pseudo-coherent filtered-colimit API.

@stack 0G8W
-/

open CategoryTheory CategoryTheory.Limits

universe u v

/- The additive-group-valued derived Ext functor is canonical setup data, not a separate clause of
Lemma 15.66.1. -/
#check @CategoryTheory.DerivedCategory.Ext.addCommGrpFunctor

/- Lemma 15.66.1 (1): below degree `-m`, the canonical filtered-colimit Ext
comparison is invertible. -/

/- Lemma 15.66.1 (2): at degree `-m`, the canonical filtered-colimit Ext
comparison is injective. -/

