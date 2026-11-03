/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndSmooth.Basic
public import ReasLib.RingTheory.Regular.RingMap
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Noetherian fibers of ind-smooth maps

@stack 07EP
-/

namespace RingHom.IndSmooth

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}

end RingHom.IndSmooth
