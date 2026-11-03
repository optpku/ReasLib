/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Finiteness

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory GrothendieckTopology

noncomputable section

universe u v w

/- Lemma 59.84.2: for a Noetherian ring `Λ`, an algebraically closed field `k`,
and a finite morphism `f : X.left ⟶ Y.left` of separated finite-type `k`-schemes
of dimension at most one, if the canonical module-valued degree-`q` étale
cohomology of `F` is a finite `Λ`-module, then the same holds for `Y` and the
continuous sheaf pushforward of `smallEtalePullback f`. -/

