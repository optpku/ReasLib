/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Locus

/-!
# Quasi-finite part of a locally finite-type morphism of algebraic spaces

A locally finite-type morphism of algebraic spaces has a canonical open
subspace of the source on which it is locally quasi-finite, the relative
dimension is at least `1` off that open, and formation of the open commutes
with arbitrary base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.34.7 (1): The canonical open subspace of a locally finite-type
morphism is locally quasi-finite over the target, and the relative dimension
at each point outside this open is at least one. -/

/- Lemma 67.34.7 (2): Formation of the canonical quasi-finite open subspace
commutes with arbitrary base change. -/

end AlgebraicGeometry.AlgebraicSpace
