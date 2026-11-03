/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

/- Lemma 48.21.1: let `S` be Noetherian, let `ωS` be a dualizing complex on `S`, and
let `X` be of finite type over `S` with dualizing complex `ωX` normalized relative to `ωS`.
If closed points `x : X` and `s : S` satisfy `X.obj.hom x = s`, and the derived stalk of
`ωS` at `s` is normalized dualizing over `𝒪_{S,s}`, then the derived stalk of `ωX` at `x`
is normalized dualizing over `𝒪_{X,x}`. -/

