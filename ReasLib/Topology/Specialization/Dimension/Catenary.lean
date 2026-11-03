/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Catenary
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.Topology.Noetherian.Basic
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Catenarity from Dimension Functions

This module connects a dimension function on a quasi-sober space to the
catenary interval API on irreducible closed subsets.
-/

@[expose] public section

universe u

open TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

namespace IsDimensionFunction

variable [QuasiSober X] {δ : X → ℤ}

section LocallyNoetherian

variable [LocallyNoetherianSpace X] {δ' : X → ℤ}

end LocallyNoetherian

end IsDimensionFunction

namespace TopologicalSpace.CatenarySpace

variable [LocallyNoetherianSpace X] [QuasiSober X] [T0Space X] [CatenarySpace X]

end TopologicalSpace.CatenarySpace

namespace TopologicalSpace

variable [LocallyNoetherianSpace X] [QuasiSober X] [T0Space X]

end TopologicalSpace
