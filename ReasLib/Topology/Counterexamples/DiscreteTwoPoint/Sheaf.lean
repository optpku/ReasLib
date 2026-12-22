/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Counterexamples.DiscreteTwoPoint.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaf counterexample for the discrete two-point collapse

The finite-colimit criterion used by this example is mathlib's
`preservesFiniteColimits_of_preservesInitial_and_pushouts`; this module only
owns the concrete pushforward and its two non-preservation statements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace TopCat.Counterexample.DiscreteTwoPoint

/-- Direct image of type-valued sheaves along the discrete two-point collapse. -/
noncomputable def pushforward : (TopCat.discrete.obj (Fin 2)).Sheaf Type ⥤ (TopCat.discrete.obj PUnit).Sheaf Type :=
  TopCat.Sheaf.pushforward Type collapse

end TopCat.Counterexample.DiscreteTwoPoint
