/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent.Singleton
import StacksCheckRecall

/-!
# Decent algebraic spaces with a singleton underlying space

A decent algebraic space whose space of points is a singleton is a scheme. If it
is moreover reduced, it is isomorphic over the base to the spectrum of a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.14.2 (1): If `X` is a decent algebraic space over a scheme `S` and
`Points X` is a singleton, then `X` is a scheme. -/

/- Lemma 68.14.2 (2): If `X` is a reduced decent algebraic space over a scheme `S`
and `Points X` is a singleton, then there exist a field `k` and a morphism
`σ : Spec (.of k) ⟶ S` such that `X` is isomorphic over `S` to
`ofOver (Over.mk σ)`. -/

