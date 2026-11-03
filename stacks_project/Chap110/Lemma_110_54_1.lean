/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreserving.Counterexamples
import StacksCheckRecall

/-!
# Limit preserving on objects, not limit preserving
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
universe u

/- Lemma 110.54.1: for a nonempty scheme `S` there exists a stack in groupoids
`p : 𝒳 ⟶ (Sch/S)_fppf` that is limit preserving on objects, while `𝒳` is not
limit preserving. -/

