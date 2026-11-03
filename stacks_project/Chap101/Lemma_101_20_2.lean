/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Points
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupoidAlgebraicSpace

/- Lemma 101.20.2 (1): let `(U, R, s, t, c)` be a groupoid in algebraic spaces
such that `s, t : R ⟶ U` are flat and locally of finite presentation. Consider
the algebraic stack `X = [U / R]`. Then the image of `|R| → |U| × |U|` is an
equivalence relation. -/

/- Lemma 101.20.2 (2): let `(U, R, s, t, c)` be a groupoid in algebraic spaces
such that `s, t : R ⟶ U` are flat and locally of finite presentation. Consider
the algebraic stack `X = [U / R]`. Then `|X|` is the quotient of `|U|` by this
equivalence relation. -/

