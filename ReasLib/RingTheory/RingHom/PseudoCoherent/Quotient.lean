/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import ReasLib.RingTheory.RingHom.PseudoCoherent.Basic

/-!
# Pseudo-coherent ring maps and ideal quotients

This module re-exports the definition of a pseudo-coherent commutative ring map, which requires
finite type and relative pseudo-coherence of the target as a module over itself. It also re-exports
flatness of ring maps, finitely presented algebras, and the construction of quotient rings by
ideals.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace RingHom.IsPseudoCoherentRingMap

end RingHom.IsPseudoCoherentRingMap
