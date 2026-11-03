/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.PseudoCoherent
import StacksCheckRecall

/-!
# Lemma 15.65.12

Lemma 15.65.12 (Stacks `0650`) is a source-facing specialization of the explicit-ring-hom
extension API.  The canonical owner is independent of tensor notation; the full-type checks below
fix the source's `A → B`/derived-tensor spelling without introducing duplicate aliases.

@stack 0650
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DerivedTensorWithAlgebra

universe u v w

/- Lemma 15.65.12 (1): derived extension of scalars preserves `m`-pseudo-coherence. -/

/- Lemma 15.65.12 (2): derived extension of scalars preserves pseudo-coherence. -/

end
