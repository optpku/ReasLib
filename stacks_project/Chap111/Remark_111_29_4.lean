/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Polynomial.FiniteLocallyFree
import StacksCheckRecall

@[expose] public section

open Polynomial

/- Remark 111.29.4 (1): if `h ∈ ℤ[X]` is monic of degree `d` with `0 < d`, then the map
`ℤ[X] →+* ℤ[X]` sending `X` to `h` is finite locally free of rank `d`. -/

/- Remark 111.29.4 (2): if `h ∈ ℤ[X]` is monic of degree `d` with `0 < d`, then for every
prime `p` the map `(ZMod p)[X] →+* (ZMod p)[X]` sending `X` to
`h.map (Int.castRingHom (ZMod p))` is finite locally free of rank `d`. -/

