/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Blowup
public import stacks_project.Chap38.«38_36_0_1»
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

/- Lemma 38.36.1: a sheaf on the big ph site over `S` sends a blowup square to a
pullback square of types. Here `sq.X₁`, `sq.X₂`, `sq.X₃`, and `sq.X₄` represent
`E`, `X'`, `Z`, and `X`, respectively. -/

