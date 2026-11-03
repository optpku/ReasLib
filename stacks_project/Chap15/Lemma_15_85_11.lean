/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.Composition
import StacksCheckRecall

/-!
# Lemma 15.85.11 (0AJT)

@stack 0AJT
-/

@[expose] public section

open CategoryTheory

universe w v u

/- Lemma 15.85.11 (Stacks `0AJT`): the composite vanishes under the source's `H⁰` and
`H⁻¹` vanishing hypotheses. -/

