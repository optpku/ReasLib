/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Maximal
public import ReasLib.RingTheory.Depth.Equiv
public import ReasLib.RingTheory.Depth.Exact
public import ReasLib.RingTheory.Depth.SupportDim

/-!
# Depth bounds for Cohen--Macaulay local rings

This leaf collects the reusable dimension and finite-free consequences of a local
Cohen--Macaulay hypothesis.  The statements are phrased for arbitrary module universes and live
under the `Module` owner namespace; chapter entries should use these facts instead of rebuilding
support-dimension arguments and finite-basis transports privately.

@stack 00NE
@stack 00NG
@stack 00NF
-/

@[expose] public section

universe u v

open CategoryTheory

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace MaximalCohenMacaulay

end MaximalCohenMacaulay

end Module
