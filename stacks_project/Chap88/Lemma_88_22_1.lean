/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.FlatLocus
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.FlatLocus.Affine

/-!
# Lemma 88.22.1

A locally Noetherian formal algebraic space over a complete discrete valuation
ring admits a closed flat formal subspace with universal factorization from
locally Noetherian formal spaces flat over the base.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 88.22.1: The flat locus is a closed flat formal subspace through which
every morphism from a locally Noetherian formal space flat over the base factors. -/

