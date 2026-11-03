/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.EtaleLocalization
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 92.26.2. For a commutative square of algebraic spaces over a scheme with
étale vertical maps, the restriction of `L_{X/Y}` to the small étale site of `U`
is canonically identified with `L_{U/V}` in `D(𝒪_U)`. -/

