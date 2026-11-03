/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ContinuousRepresentation.Tangent
import StacksCheckRecall

/-!
# Tangent space and infinitesimal automorphisms of continuous representations
-/

open CategoryTheory Functor

universe u

/- Lemma 93.6.3
The tangent space identifies with continuous first cohomology of the conjugation
representation, and infinitesimal automorphisms identify with degree-zero cohomology.
The infinitesimal space is finite-dimensional; the tangent space is finite-dimensional
when the topological group is topologically finitely generated. -/

