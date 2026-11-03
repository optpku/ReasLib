/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Constructible
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

/- Lemma 32.4.10: a locally constructible subset at one stage that contains the image of the
limit contains the transition images from all sufficiently large stages. -/

