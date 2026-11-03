/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ElementaryDistinguishedSquare.Pushout
import StacksCheckRecall

/-!
# Lemma 81.9.1

The fibre-product square of an elementary distinguished square of algebraic
spaces over a scheme `S` is a pushout in `AlgebraicSpace S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 81.9.1. Let `S` be a scheme. Let `(U ⊂ W, f : V ⟶ W)` be an elementary
distinguished square of algebraic spaces over `S`. Then the fibre-product square
`U ×_W V ⟶ V`, `U ×_W V ⟶ U`, `U ⟶ W`, `V ⟶ W` is a pushout in `AlgebraicSpace S`. -/

/- The chosen fibre product `U ×_W V` of an elementary distinguished square
`(j : U ⟶ W, f : V ⟶ W)` is a pushout square in `AlgebraicSpace S`. -/

