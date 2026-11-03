/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Subspace

/-!
# Lemma 66.12.2

Canonical bijection between `R`-invariant locally closed subschemes of `U` and locally closed
subspaces of the associated algebraic space `X = U / R`, with closed and open immersions
transported along the correspondence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PreRelation
open MorphismProperty

noncomputable section

universe u

/- Lemma 66.12.2: invariant locally closed subschemes correspond canonically to locally closed
subspaces of the quotient, with openness and closedness preserved and reflected. -/

