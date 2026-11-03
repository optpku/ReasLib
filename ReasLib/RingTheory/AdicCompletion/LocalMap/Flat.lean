/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.AdicCompletion.LocalMap
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat local maps and maximal-ideal completions

A flat local map of Noetherian local rings which preserves both the maximal ideal and the residue
field induces a bijection on maximal-ideal completions.

@stack 0C4G
@stack 0AGX
-/

@[expose] public section

open IsLocalRing

universe u v

namespace AdicCompletion

end AdicCompletion
