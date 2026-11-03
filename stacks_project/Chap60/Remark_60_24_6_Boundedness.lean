/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Crystalline.HigherDirectImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Crystalline
open SheafOfModules

universe u

/- Remark 60.24.6 (Boundedness): in the situation of Remark 60.24.1, assume
that `S ⟶ S'` is quasi-compact and quasi-separated and that `X ⟶ S₀` is of
finite type and quasi-separated. Then there exists an integer `i₀` such that
for any crystal `F` in quasi-coherent `𝒪_{X/S}`-modules we have
`R^i f_cris,* F = 0` for all `i > i₀`. -/

