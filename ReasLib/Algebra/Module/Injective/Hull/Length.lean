/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Hull
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Injective hulls, module length, and residue fields

This module re-exports injective hulls, the construction of the residue field
of a local ring, and module length. The length API identifies finite length
with the existence of a finite composition series and gives additivity in
short exact sequences.
-/

@[expose] public section

universe u v w

