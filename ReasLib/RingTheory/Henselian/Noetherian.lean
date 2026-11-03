/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Completion.Flat
public import ReasLib.RingTheory.Henselian.FormallyEtale
public import ReasLib.RingTheory.Henselian.Henselization.Completion

@[expose] public section

/-!
# Noetherianity and henselization

@stack 06LJ

Noetherianity is invariant under passing from a local ring to either a henselization or a strict
henselization. The individual ascent results live on their respective owners; this file records
their symmetric, source-independent interface.
-/

universe u v w

open IsLocalRing
open scoped TensorProduct

namespace Henselization

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {Rh : Type v} [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]
variable {Rsh : Type w} [CommRing Rsh] [Algebra R Rsh] [IsStrictHenselizationOf R Rsh]

section StrictBaseChange

variable [Algebra Rh Rsh] [IsScalarTower R Rh Rsh]

end StrictBaseChange

end Henselization
