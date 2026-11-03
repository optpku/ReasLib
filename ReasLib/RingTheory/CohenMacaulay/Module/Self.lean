/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module.Dimension
public import ReasLib.RingTheory.CohenMacaulay.Module.Local
public import ReasLib.RingTheory.CohenMacaulay.Module.PrimeChain
public import ReasLib.RingTheory.Module.Support.Self
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohen-Macaulay self-modules

@stack 00N9
@stack 00NA
@stack 00NB

These are the ring-facing specializations of the corresponding module theorems. Keeping them in
one leaf avoids rebuilding the `Module.CohenMacaulay R R` instance and the full-support bridge at
each source use site.
-/

@[expose] public section

universe u

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable [Module.CohenMacaulay R R]

end Module.CohenMacaulay
