/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.LogPole.EtaleLocal
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.DeRham.LogPole

universe u

/- Remark 50.15.9: if `S` is locally Noetherian, `X` is locally of finite type over `S`,
`Y ⊂ X` is an effective Cartier divisor, and every point of `Y` admits a diagram of
`S`-schemes `X ← U → V` with `φ` étale and the restriction of `ψ` to `φ⁻¹(Y)` étale,
then the relative de Rham complex of logarithmic poles along `Y` is defined. -/

