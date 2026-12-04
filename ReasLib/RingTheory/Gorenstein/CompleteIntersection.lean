/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.Gorenstein.Ring

/-!
# Local complete intersection maps and Gorenstein rings

This module re-exports local complete intersection ring homomorphisms, defined using
locally Koszul-regular presentations, and Gorenstein rings, defined by a Noetherian
condition and the Gorenstein property at every prime localization. It also re-exports
the attribute for Stacks Project references.
-/

@[expose] public section

universe u v

namespace RingHom.IsLocalCompleteIntersection

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

end RingHom.IsLocalCompleteIntersection
