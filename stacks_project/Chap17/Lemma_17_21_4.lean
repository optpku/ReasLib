/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Sequence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Sequence
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open SheafOfModules.RingedSite

universe u

/- Lemma 17.21.4 (01CJ) (1): an exact pair of module sheaves with epimorphic final map induces
the canonical exact symmetric-power pair, again with epimorphic final map. -/

/- Lemma 17.21.4 (01CJ) (2): the corresponding exterior-power pair is exact and ends in an
epimorphism. -/

/- The reusable data and the two atomic conclusions are also available independently. -/

/- The two sequence maps are exposed without unfolding the bundled short complex. -/

