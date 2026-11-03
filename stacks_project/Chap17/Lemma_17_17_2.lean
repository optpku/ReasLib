/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.Algebra.Category.ModuleCat.Flat
import StacksCheckRecall

@[expose] public section

/- Lemma 17.17.2 (05NE): a module sheaf is flat if and only if all of its stalks are flat over
the corresponding stalk rings. -/

/- Stalk values are bundled module objects; the generic categorical bridge transports their
algebraic flatness predicate across comparison isomorphisms. -/

