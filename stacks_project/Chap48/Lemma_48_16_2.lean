/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap48.Lemma_48_16_2_Instances
public import stacks_project.Chap48.Lemma_48_16_2_Comparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.16.2: for a morphism `f : X ⟶ Y` in
`Scheme.FiniteTypeSeparatedOver S`, the bounded-below upper-shriek functor is independent,
up to canonical isomorphism, of the choice of compactification. -/

