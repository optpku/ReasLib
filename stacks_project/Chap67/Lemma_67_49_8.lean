/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Absolute.Properties
import StacksCheckRecall

/-!
# Properties of the absolute normalization of an algebraic space

Lemma 67.49.8 records that the chosen absolute normalization `X.normalization`
of an algebraic space satisfying the equivalent conditions of Lemma 67.49.1 is
normal, that `X.normalizationTo` is integral and surjective, that it bijects
codimension-`0` points, and that morphisms from normal algebraic spaces sending
codimension-`0` points to codimension-`0` points lift uniquely through it.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.49.8 (1): let `S` be a scheme and let `X` be an algebraic space over
`S` satisfying the equivalent conditions of Lemma 67.49.1. Then the absolute
normalization `X.normalization` is a normal algebraic space. -/

/- Lemma 67.49.8 (2): let `S` be a scheme and let `X` be an algebraic space over
`S` satisfying the equivalent conditions of Lemma 67.49.1. Then the canonical
morphism `X.normalizationTo` is integral. -/

/- Lemma 67.49.8 (2): let `S` be a scheme and let `X` be an algebraic space over
`S` satisfying the equivalent conditions of Lemma 67.49.1. Then the canonical
morphism `X.normalizationTo` is surjective. -/

/- Lemma 67.49.8 (3): let `S` be a scheme and let `X` be an algebraic space over
`S` satisfying the equivalent conditions of Lemma 67.49.1. Then
`Points.map X.normalizationTo` induces a bijection between the sets of
codimension-`0` points of `X.normalization` and of `X`, in the sense of
Definition 66.10.2. -/

/- Lemma 67.49.8 (4): let `S` be a scheme and let `X` be an algebraic space over
`S` satisfying the equivalent conditions of Lemma 67.49.1. If `Z` is a normal
algebraic space over `S` and `f : Z ⟶ X` sends every codimension-`0` point of
`Z` to a codimension-`0` point of `X`, then there is a unique factorization
`f = h ≫ X.normalizationTo`. -/

end AlgebraicGeometry.AlgebraicSpace
