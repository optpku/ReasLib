/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.RingTheory.Depth

/-!
# Flat ring homomorphisms and module depth

This module re-exports flat ring homomorphisms and basic results on Noetherian rings and
modules. It also re-exports depth with respect to an ideal, defined using lengths of
regular sequences, and its specialization to the maximal ideal of a local ring.
-/

@[expose] public section

universe u v

namespace RingHom.Flat.Local

end RingHom.Flat.Local
