/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.FourierMukai.Representability
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.SchemeOverField.PerfectDerived

universe u

/- Theorem 57.13.3 (Orlov): for a field `k` and smooth proper `k`-schemes `X`, `Y`
with `X` projective over `k`, every `k`-linear fully faithful exact functor
`F : PerfectDerived X ⥤ PerfectDerived Y` is a Fourier–Mukai functor for some
kernel in `D_perf(𝒪_{X ×_k Y})`. -/

