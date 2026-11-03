/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HyperplaneSection.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- Remark 33.35.5: for every integral twist, a short exact hyperplane-section sequence
`0 ⟶ ℱ(d - 1) ⟶ ℱ(d) ⟶ i_*i^*ℱ(d) ⟶ 0` induces an exact cohomology sequence; when the
hyperplane is identified with `ℙ^(n - 1)_k`, the pushforward terms are the cohomology of the
corresponding restricted twists on that projective space. -/

