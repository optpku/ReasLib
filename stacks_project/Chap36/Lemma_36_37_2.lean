/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Resolution
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 36.37.2: on a quasi-compact and quasi-separated scheme with the resolution property,
every perfect object of `D(𝒪_X)` is represented by a bounded complex of finite locally free
`𝒪_X`-modules. -/

