/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.ProductCriterion
import StacksCheckRecall

/-!
# Pseudo-coherence through product comparisons

This file is the source-facing recall for Lemma 15.66.5.

@stack 0CYB
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.66.5 (1): for `K ∈ D⁻(R)`, pseudo-coherence is equivalent to derived tensoring by
`K` commuting with products of arbitrary, constant, or regular module families. -/

/- Lemma 15.66.5 (2): `m`-pseudo-coherence is detected by the same comparisons on homology above
degree `m`, together with epimorphy in degree `m`. -/

/- The comparison morphism and its cutoff predicate are canonical setup owners. -/

#check @DerivedCategory.IsPseudoCoherent.ProductCriterion.IsIsoAboveAndEpiAt
