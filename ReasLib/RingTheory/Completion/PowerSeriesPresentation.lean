/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.Completion.CohenRing
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.RegularLocalRing.Fiber
public import ReasLib.RingTheory.RegularLocalRing.Flatness
public import ReasLib.RingTheory.RegularLocalRing.Parameters
import Mathlib.Tactic.CrossRefAttribute

/-!
# Power Series Presentations of Complete Local Homomorphisms

A local homomorphism of Noetherian complete local rings admits compatible power series
presentations.  The coefficient rings are fields in equal characteristic and Cohen rings in mixed
characteristic.  The comparison map is flat and has regular closed fiber.

@stack 07NN
-/

@[expose] public section

open IsLocalRing
open CategoryTheory CommRingCat

universe u

