/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.ProjectionFormula
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ChowGroup AlgebraicGeometry.BivariantClass

universe u

/- Lemma 42.59.13 (1): the general regular-scheme theorem applies to `f.left` in
Situation 42.7.1, where `X` and `Y` are locally of finite type over `S`, quasi-compact,
regular, finite-dimensional, and have affine diagonal. -/

/- Lemma 42.59.13 (2): if the Gysin map exists and `f` is proper, then
`f_*(α · f^!β) = f_*α · β` for all rational Chow classes. -/

