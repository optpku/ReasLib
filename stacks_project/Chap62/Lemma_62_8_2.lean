/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.Functoriality
public import stacks_project.Chap62.Lemma_62_8_2_Effective
public import stacks_project.Chap62.Lemma_62_8_2_Operations

/-!
# Functoriality of effective relative cycles

Restriction, base change, flat pullback, and proper pushforward preserve
effectiveness of relative `r`-cycles.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/-Lemma 62.8.2-/

