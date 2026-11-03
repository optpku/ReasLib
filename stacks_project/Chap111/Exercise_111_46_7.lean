/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.GenusSeven
import StacksCheckRecall

/-!
# Exercise 111.46.7

Partial criteria for linear series of degree `d` and dimension `r` on smooth
projective curves of genus `7`, including base-point-freeness and closed
embeddings on selected curve strata.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Curve
open AlgebraicGeometry.LinearSeries
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Exercise 111.46.7 (1): a linear series of degree `d` and dimension `r` exists
on some smooth projective curve of genus `7` if and only if it satisfies the
Clifford bound `2 * r ≤ d` or the Riemann–Roch bound `r + 7 ≤ d`. -/

/- Exercise 111.46.7 (2): a base-point-free linear series of degree `d` and
dimension `r` on some smooth projective curve of genus `7` is either the trivial
series or has positive dimension and satisfies the Clifford–Riemann–Roch
existence bound. -/

/- Exercise 111.46.7 (3): a linear series of degree `d` and dimension `r`
induces a closed embedding into `ℙ^r` on some smooth projective curve of genus
`7` whenever it is a canonical series or a complete nonspecial series of degree
at least `15`. -/

/- Exercise 111.46.7 (4): on a Brill–Noether-general smooth projective curve of
genus `7`, a linear series of degree `d` and dimension `r` exists if and only if
the Brill–Noether number `ρ(7, r, d)` is nonnegative. -/

/- Exercise 111.46.7 (5): a complete linear series on a Brill–Noether-general
genus-`7` curve is base-point-free if it has degree `0` or if there is no series
of the same dimension and degree `d - 1`. -/

/- Exercise 111.46.7 (6): a complete canonical series on a Brill–Noether-general
genus-`7` curve induces a closed embedding into `ℙ^6`, and every complete series
of degree at least `15` induces a closed embedding into `ℙ^r`. -/

/- Exercise 111.46.7 (7): on a hyperelliptic smooth projective curve of genus
`7`, a linear series of degree `d` and dimension `r` exists if and only if it
satisfies the Clifford bound `2 * r ≤ d` or the Riemann–Roch bound `r + 7 ≤ d`. -/

/- Exercise 111.46.7 (8): a complete series of degree at least `14` on a
hyperelliptic genus-`7` curve is base-point-free, as is the pure hyperelliptic
series of degree `2 * r` and dimension `r` for `1 ≤ r ≤ 6`. -/

/- Exercise 111.46.7 (9): a complete linear series of degree at least `15` on a
hyperelliptic genus-`7` curve induces a closed embedding into `ℙ^r`. -/

/- Exercise 111.46.7 (10): a trigonal non-hyperelliptic genus-`7` curve admits a
series of degree `3` and dimension `1`, and every series satisfies the
Clifford–Riemann–Roch necessary bound. -/

/- Exercise 111.46.7 (11): the complete trigonal series of degree `3` and
dimension `1` on a trigonal non-hyperelliptic genus-`7` curve is base-point-free,
as is every complete series of degree at least `14`. -/

/- Exercise 111.46.7 (12): a complete canonical series on a trigonal
non-hyperelliptic genus-`7` curve induces a closed embedding into `ℙ^6`, and
every complete series of degree at least `15` induces a closed embedding into `ℙ^r`. -/

/- Supplementary genus-seven existence result. -/

/- Supplementary hyperelliptic-multiple existence result. -/

/- Supplementary nonspecial existence result. -/

/- Supplementary trigonal sufficient existence result. -/

