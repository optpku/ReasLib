/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Prorepresentable
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Definition 90.22.1: a groupoid in functors on `ArtinianLocalAlgCat Λ k` is prorepresentable
if it is isomorphic to the restriction of a representable groupoid in functors
`(coyoneda.obj (op R0), coyoneda.obj (op R1), s, t, c)` on `CompleteLocalAlgCat Λ k`. -/

