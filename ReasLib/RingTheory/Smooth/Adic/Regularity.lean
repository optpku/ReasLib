/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Separable.Generated.Properties
public import ReasLib.RingTheory.RegularLocalRing.Parameters
public import ReasLib.RingTheory.Smooth.Adic.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic Formal Smoothness and Regular Local Rings

For a Noetherian local algebra over a field, maximal-ideal-adic formal smoothness implies
regularity.  Separability of the residue-field extension gives the converse.

@stack 07EI
@stack 07EJ
-/

@[expose] public section

open IsLocalRing

universe u v

