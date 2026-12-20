/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Ideals of Definition in Local Rings

@stack 00K7
@stack 07DU
@stack 07FE

This module owns the algebraic local-ring meaning of an ideal of definition: its radical is the
maximal ideal.  It is distinct from the topological notion in `TopologicalRing.Ideal`.
-/

universe u

namespace Ideal

section

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- An ideal of a local ring is an ideal of definition when its radical is the maximal ideal. -/
@[stacks 07DU]
def IsIdealOfDefinition (I : Ideal R) : Prop :=
  I.radical = IsLocalRing.maximalIdeal R

namespace IsIdealOfDefinition

end IsIdealOfDefinition

end

end Ideal
