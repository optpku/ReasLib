/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalCompleteIntersection.Finiteness
import StacksCheckRecall

/-!
# Finiteness properties of local complete intersection morphisms of algebraic spaces

A local complete intersection morphism of algebraic spaces is locally of
finite presentation, pseudo-coherent, and perfect.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.48.3 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a local complete
intersection morphism of algebraic spaces over `S`. Then `f` is locally of
finite presentation. -/

/- Lemma 76.48.3 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a local complete
intersection morphism of algebraic spaces over `S`. Then `f` is
pseudo-coherent. -/

/- Lemma 76.48.3 (3): Let `S` be a scheme. Let `f : X ⟶ Y` be a local complete
intersection morphism of algebraic spaces over `S`. Then `f` is perfect. -/

end AlgebraicGeometry.AlgebraicSpace
