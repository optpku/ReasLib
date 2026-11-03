/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import stacks_project.Chap35.Definition_35_34_3_DescentData
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe u

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)
variable (sq : ChosenPullback f f) (sq₃ : ChosenPullback₃ sq sq sq)

/- Remark 35.34.2 (1): the comparison between the two pullbacks of a scheme descent datum
to a chosen pairwise overlap is an isomorphism. -/

/- Remark 35.34.2 (2): the comparison isomorphisms satisfy the cocycle equation after
pullback to a chosen triple overlap. -/

