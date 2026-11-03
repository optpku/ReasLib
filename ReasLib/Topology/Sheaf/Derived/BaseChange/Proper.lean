/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Maps.Proper.Characterization
public import ReasLib.Topology.Sheaf.Derived.BaseChange.BoundedBelow
import Mathlib.Tactic.CrossRefAttribute

/-!
# Proper base change for bounded-below abelian sheaves

This leaf contains only the topological input that makes the generic bounded-below sheaf
base-change comparison invertible. Properness in the source means `IsProperMap` together with
`IsSeparatedMap`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory TopCat

noncomputable section

universe u

namespace TopCat.Sheaf.BoundedBaseChange

variable {X X' Y Y' : TopCat.{u}}

end TopCat.Sheaf.BoundedBaseChange
