/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.FinitePresentation
public import stacks_project.Chap39.Lemma_39_13_4_Groupoid

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology

universe u

/- Lemma 40.14.3: If the source and target maps of a groupoid scheme are finite and of finite
presentation, the invariant open thickening can be chosen with a finitely presented closed
immersion, and every point whose orbit consists of generic points belongs to that open. -/

