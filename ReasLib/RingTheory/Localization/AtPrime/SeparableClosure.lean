/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.SeparableClosure.Map
public import ReasLib.RingTheory.Localization.AtPrime.ResidueField
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Separable closures of prime-local residue fields

This leaf applies the map-oriented separable-closure API to the canonical
residue-field map of a prime localization.  The underlying map remains owned
by `Localization.AtPrime.ResidueField` so callers that do not need field
theory avoid this import.

@stack 04GW
-/

universe u v

namespace Localization.AtPrime

end Localization.AtPrime
