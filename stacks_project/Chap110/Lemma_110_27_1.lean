/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Topology.QuasiCompactOpen
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

universe u

open AlgebraicGeometry
open scoped AlgebraicGeometry

/- Lemma 110.27.1 (1): there exist an affine scheme `S` and an affine open
`U ⊂ S` such that there is no quasi-compact open `V ⊂ S` with `U ⊓ V = ⊥`
and `U ⊔ V` dense in `S`. -/

/- Lemma 110.27.1 (2): there exist an affine scheme `S` and a closed point
`s ∈ S` such that `S \ {s}` contains no quasi-compact open that is dense in
`S \ {s}`. -/

