/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.LiftingSquare
public import ReasLib.RingTheory.RingHom.SmallExtension
public import ReasLib.RingTheory.RingHom.SquareZero.Local
public import ReasLib.RingTheory.Smooth.Adic.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local lifting criteria for maximal-ideal-adic formal smoothness

The reusable predicates in this file express infinitesimal lifting through
commutative squares.  Closed points and residue-field maps are taken from the
extension map itself, so the public statements require no theorem-produced
local instances on target rings.

@stack 0DYG
-/

universe u v w x

namespace RingHom.MaximalIdealAdic

end RingHom.MaximalIdealAdic
