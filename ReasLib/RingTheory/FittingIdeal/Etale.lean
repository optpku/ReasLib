/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FittingIdeal.Basic
public import ReasLib.RingTheory.Flatness.LocallyFree
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fitting ideals, locally free modules, and étale algebras

This module re-exports intrinsic Fitting ideals and the theory of modules that become free
on a standard-open cover, including finite locally free modules of constant rank. It also
re-exports the basic theory of étale algebras, localization away from an element, and
finitely generated ideals.
-/

@[expose] public section

open scoped FittingIdeal

universe u v

namespace FittingIdeal

end FittingIdeal
