/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Tensor
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DerivedTensorProduct

universe u

/-!
# Lemma 15.65.16: pseudo-coherence and derived tensor products

The reusable tensor-closure theorems are owned by
`CategoryTheory.DerivedCategory.IsMPseudoCoherent.tensor` and
`CategoryTheory.DerivedCategory.IsPseudoCoherent.tensor`.  The standard t-structure condition
`K.IsLE a` is the canonical formalization of vanishing of `H^i(K)` for `i > a`.

@stack 0DJE
-/

/- Lemma 15.65.16 (1), tag `0DJE`: bounded pseudo-coherence of a derived tensor product. -/
/- Lemma 15.65.16 (2), tag `0DJE`: pseudo-coherence is closed under derived tensor products. -/
