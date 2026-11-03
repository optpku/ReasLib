/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Normalization.FiniteComponents

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 29.54.5 (1)

For a scheme whose quasi-compact opens have finitely many irreducible components, its
normalization is covered by pairwise disjoint normal integral open subschemes.
-/

variable (X : Scheme.{u}) [HasFiniteIrreducibleComponentsOnCompactOpens X]

/- Lemma 29.54.5 (2a): the normalization morphism is integral. -/

/- Lemma 29.54.5 (2b): the normalization morphism is surjective. -/

/- Lemma 29.54.5 (2c): the normalization morphism bijects generic points. -/

/- Lemma 29.54.5 (3): birational integral morphisms admit a normalization factorization. -/

/- Lemma 29.54.5 (4): maps from normal schemes lift uniquely through normalization. -/

end AlgebraicGeometry.Scheme
