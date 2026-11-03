/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Regular.RingMap
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Fibers of regular ring maps

This module collects intrinsic ring-theoretic consequences of the fiber clause
in `RingHom.Regular`.

@stack 07BZ
-/

namespace RingHom.Regular

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}

end RingHom.Regular
