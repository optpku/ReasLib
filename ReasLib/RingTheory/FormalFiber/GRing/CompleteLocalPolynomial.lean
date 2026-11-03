/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Regular.GRing.CompleteLocal
public import ReasLib.RingTheory.Regular.GRing.EssentialFiniteness
import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal fibers of a polynomial ring over a complete local domain

@stack 07PU
-/

@[expose] public section

noncomputable section

open Algebra IsLocalRing
open scoped Polynomial

universe u v

