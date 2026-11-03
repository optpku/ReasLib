/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap39.Definition_39_3_1_PreRelation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 39.13.3: an equivalence relation over a scheme has a unique composition on
composable arrows, characterized by its target and source. -/

