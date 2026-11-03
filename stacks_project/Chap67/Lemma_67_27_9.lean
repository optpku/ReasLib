/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Fiber
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 67.27.9: If `S` is a scheme and `f : X ⟶ Y` is a finite-type morphism
of algebraic spaces over `S`, then for every `y` in `Points Y` the set of
points of `Points X` lying over `y` at which `f` is quasi-finite is finite. -/

