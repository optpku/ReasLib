/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.Factorization
import StacksCheckRecall

/-!
# Open-then-closed factorizations of quasi-compact immersions

A quasi-compact immersion of algebraic spaces over a scheme factors as an
open immersion followed by a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsImmersion

/- Lemma 67.12.6: Let `S` be a scheme. Let `f : Z ⟶ X` be an immersion of
algebraic spaces over `S`. Assume `f` is quasi-compact. There exists a
factorization `Z ⟶ Zbar ⟶ X` where `Z ⟶ Zbar` is an open immersion and
`Zbar ⟶ X` is a closed immersion. -/

/- A quasi-compact morphism of algebraic spaces is an immersion if and only if
it factors as an open immersion followed by a closed immersion. -/

end IsImmersion

end AlgebraicGeometry.AlgebraicSpace
