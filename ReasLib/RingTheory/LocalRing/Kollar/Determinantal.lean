/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Kollar

/-!
# Kollar's determinantal local data

This leaf owns the local determinantal data used to construct Kollar's
exceptional finite extension.  It is stated independently of the Chapter 10
presentation so later applications can import it directly.
-/

@[expose] public section

universe u

namespace IsLocalRing.Kollar.Determinantal

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]

end IsLocalRing.Kollar.Determinantal
