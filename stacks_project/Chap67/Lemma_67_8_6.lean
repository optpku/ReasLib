/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Surjective
import StacksCheckRecall

/-!
# Quasi-compactness along a surjection of algebraic spaces

A surjective morphism of algebraic spaces sends a quasi-compact source to a
quasi-compact target. Equivalently, quasi-compactness of morphisms cancels
along a surjection in a commutative triangle.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.8.6 (1): if `f : X ⟶ Y` is a surjective morphism of algebraic
spaces over `S` and `X` is quasi-compact, then `Y` is quasi-compact. -/

/- Lemma 67.8.6 (2): if `f : X ⟶ Y` and `q : Y ⟶ Z` are morphisms of algebraic
spaces over `S`, `f` is surjective, and the composite `f ≫ q` is quasi-compact,
then `q` is quasi-compact. -/

end AlgebraicGeometry.AlgebraicSpace
