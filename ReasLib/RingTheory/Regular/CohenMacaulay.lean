/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Ring
public import ReasLib.RingTheory.Flat.Fiber.Serre
public import ReasLib.RingTheory.Regular.RingMap
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohen-Macaulayness along Regular Ring Maps

@stack 0H7T
-/

@[expose] public section

universe u v

namespace RingHom.Regular

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.Regular
