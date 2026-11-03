/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.KrullDimension.MvPowerSeries
public import stacks_project.Chap10.Remark_10_160_9.RegularSingleton
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohen structure and complete local rings

@stack 032C

The construction of a Cohen presentation belongs to the proof stage. This file records its two
source conclusions together with the finite-variable power-series facts used by later chapters.
-/

@[expose] public section

open IsLocalRing

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

