/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Composition

@[expose] public section

open CategoryTheory

universe u

/- Lemma 27.18.2
For composable maps of graded algebras, the induced relative-projective-spectrum map has the
inverse-image composite domain, the restricted composite morphism, and the composite degreewise
twist comparison.
-/

#check
  (AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation :
    ∀ {S X : AlgebraicGeometry.Scheme.{u}}, (X ⟶ S) → Type (u + 1))

