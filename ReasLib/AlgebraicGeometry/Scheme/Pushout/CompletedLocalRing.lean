/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.SurjectivePullback
public import ReasLib.RingTheory.AdicCompletion.LocalMap

/-!
# Completed local ring tools for scheme pushouts

This module re-exports maximal-ideal completions of scheme stalks and their
maps to residue fields. It also brings together local ring map and completion
tools, surjective ring pullbacks, and the scheme-morphism API for closed
immersions, finite type, and separatedness, including schemes over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Pushout

end AlgebraicGeometry.Scheme.Pushout
