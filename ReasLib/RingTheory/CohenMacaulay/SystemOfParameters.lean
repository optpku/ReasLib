/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.RegularLocalRing.Parameters

/-!
# Cohen-Macaulay modules and systems of parameters

This module brings together the Cohen-Macaulay conditions for finite modules and the theory of
systems of parameters in local rings. A system of parameters is a family in the maximal ideal
whose length is the Krull dimension and whose generated ideal is an ideal of definition. A
regular system of parameters generates the maximal ideal itself.
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence

universe u

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R]

end Module.CohenMacaulay
