/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.FieldTheory.Separable.Generated.Properties
public import ReasLib.RingTheory.Completion.LocalRing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coefficient Fields in Complete Local Algebras

This leaf records the equal-characteristic coefficient-field section supplied by separability of
the residue field over the chosen ground field.

@stack 0C34
-/

@[expose] public section

open IsLocalRing

universe u v

