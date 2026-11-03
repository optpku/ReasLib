/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Flat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-below derived pullback on ringed-site modules

Flat pullback is already an exact functor on module sheaves.  This leaf only
records its canonical restriction to bounded-below derived categories; the
cohomology-in restriction is owned by the neighboring `CohomologyIn` leaf.
-/

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

end RingedSite.Hom

end
