/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RegularLocalRing.Parameters

@[expose] public section

/-!
# Dimension of Parameter-Ideal Quotients

@stack 02IE

The central theorem is stated for a system of parameters in an arbitrary
Noetherian local ring.  Regular-local consequences are deliberately left to
`Parameters.Properties` so this leaf remains the reusable dimension owner.
-/

universe u

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsSystemOfParameters

end IsSystemOfParameters

namespace IsPartOfRegularSystemOfParameters

end IsPartOfRegularSystemOfParameters

end IsLocalRing
