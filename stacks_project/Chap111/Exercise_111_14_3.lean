/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.PeriodicComplex
import StacksCheckRecall

@[expose] public section

universe u

/- Exercise 111.14.3: for a commutative ring `R`, `n ≥ 1`, and `n × n` matrices `A`, `B` with
`A * B = f • 1` for a nonzerodivisor `f`, the bi-infinite period-2 cochain complex of free
modules `Fin n → R ⧸ Ideal.span {f}` with even differentials induced by `B` and odd differentials
induced by `A` is acyclic. -/

