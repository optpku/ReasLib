/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.Flat

/-!
# Bootstrap-flat representable morphisms of locally Noetherian formal algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 88.13.8: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
locally Noetherian formal algebraic spaces over `S`. If `f` is representable
by algebraic spaces and flat in the sense of Bootstrap, Definition 80.4.1,
i.e. every scheme Yoneda pullback of `f` is `AlgebraicSpace.Flat`, then `f`
is flat in the sense of Definition 88.13.4. -/

