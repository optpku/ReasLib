/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.CategoryTheory.Monoidal.Flat.Exact
import StacksCheckRecall

/-!
# Lemma 17.20.4

The exactness theorem is owned for arbitrary morphisms of ringed spaces in ReasLib.  Its functor
is the canonical pullback followed by the ambient tensor-right functor.
-/

@[expose] public section

/- Lemma 17.20.4: pullback followed by tensoring with a module flat over the target is exact. -/

/- The theorem form and the generic ringed-site exact functor remain directly available. -/

/- Braiding supplies the symmetric left-tensor form without rebuilding a second exactness API. -/

