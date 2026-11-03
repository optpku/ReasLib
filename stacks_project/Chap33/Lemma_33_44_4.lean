/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.Birational
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 33.44.4 (1): pullback along a birational morphism between proper schemes of dimension at
most one over a field preserves the degree of every finite locally free module of constant rank. -/

/- Lemma 33.44.4 (2): more generally, it suffices that the morphism biject the generic points of
the one-dimensional irreducible components and induce stalk isomorphisms at those source points. -/

