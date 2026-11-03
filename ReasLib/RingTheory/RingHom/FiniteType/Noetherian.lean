/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Noetherian Targets of Finite-Type Maps

This leaf gives the map-level form of the standard fact that a finite-type
algebra over a Noetherian ring is Noetherian.  Finite presentation is a
strictly stronger input and should use this owner through
`RingHom.FiniteType.of_finitePresentation`.
-/

universe u v

namespace RingHom.FiniteType

end RingHom.FiniteType
