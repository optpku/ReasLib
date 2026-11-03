/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfSite.FullyFaithful
import StacksCheckRecall

/-!
# Lemma 65.15.2

Enlargement of big fppf sites is fully faithful on algebraic spaces, with
essential image characterized by two smaller-site surjections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite Limits

universe u v

/- Lemma 65.15.2. The functor on algebraic spaces is fully faithful, and its
essential image consists exactly of spaces admitting smaller-site surjections
onto the space and the self-fiber-product of its covering map. -/

