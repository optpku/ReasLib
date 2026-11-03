/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Lemma_52_25_1_Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.PuncturedSpectrum
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 52.25.1: every coherent triple admits a coherent extension with injective
multiplication by `f` and a compatible closed-fiber map. -/

