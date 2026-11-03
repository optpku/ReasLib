/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf.LocalSurjectivity

/-!
# Lemma 78.19.5

Equality in the fppf quotient sheaf of a pre-equivalence relation is witnessed
by relation arrows on an fppf covering, equivalently the comparison
`R ⟶ U ×_{U/R} U` is locally surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

/- Lemma 78.19.5 (1): equality of quotient-sheaf classes is witnessed by relation
points on an fppf covering. -/

/- Lemma 78.19.5 (2): the comparison `R ⟶ U ×_{U/R} U` is locally surjective
as a morphism of fppf sheaves. -/

