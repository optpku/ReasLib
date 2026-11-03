/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Presentation.Core
public import ReasLib.RingTheory.EssentialFiniteness.Basic

/-!
# Presentation Descent Along Localizations

This module records the coefficient-clearing and descended-presentation API
used to compose essentially finitely presented algebras.
-/

@[expose] public section

universe u v w

open scoped TensorProduct

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

end Algebra
