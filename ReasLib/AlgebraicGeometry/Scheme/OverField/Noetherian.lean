/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Noetherian and proper schemes over a field

This module re-exports the Noetherian and locally Noetherian conditions on
schemes, proper morphisms, and the slice category of schemes over the spectrum
of a field.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

