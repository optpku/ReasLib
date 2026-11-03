/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Descent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 62.5.9 (1): if `f : X ⟶ S` is locally of finite type and every point
of `S` lifts along `g : S' ⟶ S` to a point whose residue-field extension is
separable, then base change of families of `r`-cycles on fibres along a
cartesian square is injective. -/

/- Lemma 62.5.9 (2): in the setting of (1), a family of `r`-cycles on fibres of
`f' : X' ⟶ S'` is the unique base change of a family on `f : X ⟶ S` whenever
its pullbacks along the compatible projections of a self-fibre product of `g`
agree. -/

