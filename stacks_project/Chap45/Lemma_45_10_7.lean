/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.Degree
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

/- Lemma 45.10.7: given a scheme-valued classical Weil cohomology theory satisfying
(A), (B), and (C), a finite separable extension `k'/k`, and a geometrically irreducible
smooth projective `k'`-scheme `X` of dimension `d`, the top-degree cycle-class map
`γ : CH_0(X) → H^{2d}(X)(d)` factors through `deg : CH_0(X) → ℤ`. -/

