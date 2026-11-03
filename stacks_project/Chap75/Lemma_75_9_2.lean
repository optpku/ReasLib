/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ElementaryDistinguishedSquare.Stability
import StacksCheckRecall

/-!
# Stability of elementary distinguished squares

Elementary distinguished squares of algebraic spaces are stable under shrinking
to open subspaces, under pullback along a morphism of algebraic spaces, and
under base change along a morphism of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 75.9.2 (1). If `V' ⊂ V` and `U ⊂ U' ⊂ W` are open subspaces and
`W' = U' ∪ f(V')`, then `(U' ⊂ W', f' : V' ⟶ W')` is an elementary distinguished
square. -/

/- Lemma 75.9.2 (2). If `p : W' ⟶ W` is a morphism of algebraic spaces, then
`(p⁻¹(U) ⊂ W', V ×_W W' ⟶ W')` is an elementary distinguished square. -/

/- Lemma 75.9.2 (3). If `S' ⟶ S` is a morphism of schemes, then
`(S' ×_S U ⊂ S' ×_S W, S' ×_S V ⟶ S' ×_S W)` is an elementary distinguished
square. -/

