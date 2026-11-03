/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FiniteType.BasicOpenCover
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
import StacksCheckRecall

@[expose] public section

universe u v w x

open PrimeSpectrum
open scoped PrimeSpectrum

/- Exercise 111.23.3: Suppose that `A → B` is a ring map, with
`Spec(A) = ⋃ D(f i)` and `Spec(B) = ⋃ D(g j)`. If every mixed localization
`A_(f i) → B_(f i g j)` is of finite type, then `A → B` is of finite type. -/

