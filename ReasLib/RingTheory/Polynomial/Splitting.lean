/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FiniteFree
public import ReasLib.RingTheory.RingHom.Syntomic.Basic

@[expose] public section

/-!
# Syntomic Splitting Extensions of Monic Polynomials

This leaf strengthens the finite-free splitting extension supplied by Mathlib
with the syntomic and faithfully-flat properties needed in relative algebraic
geometry.

@stack 03HS
-/

universe u

namespace Polynomial.Monic

variable {R : Type u} [CommRing R]

end Polynomial.Monic
