/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Pullback
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 39.3.2 (1): the pullback of a pre-relation along `g : U' ⟶ U` is a
pre-relation on `U'`. -/
@[stacks 02V8] #check (@AlgebraicGeometry.Scheme.PreRelation.pullback :
  ∀ {S : AlgebraicGeometry.Scheme.{u}} {U U' : Over S},
    AlgebraicGeometry.Scheme.PreRelation U → (U' ⟶ U) →
      AlgebraicGeometry.Scheme.PreRelation U')

/- Lemma 39.3.2 (2): pullback preserves the relation condition. -/

/- Lemma 39.3.2 (3): pullback preserves pre-equivalence relations. -/

/- Lemma 39.3.2 (4): pullback preserves internal equivalence relations. -/

