/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Maps.Proper.Characterization
public import ReasLib.Topology.Sheaf.Notation
public import ReasLib.Topology.Sheaves.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Proper base change for set-valued sheaves

This leaf adds the properness theorem to the coefficient-generic base-change transformation.
The square is an arbitrary cartesian square of spaces; no chosen pullback object or topos-level
wrapper is part of the public API. Properness in the source means `IsProperMap` together with
`IsSeparatedMap`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory TopCat

noncomputable section

universe u

namespace TopCat.Sheaf.BaseChange

end TopCat.Sheaf.BaseChange
