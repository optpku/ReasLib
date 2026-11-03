/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.Ideal.Principal
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular principal quotients detected by derivations

A derivation whose value on a generator is a unit modulo that generator detects regularity of the
corresponding principal quotient.

@stack 07PF
-/

@[expose] public section

universe u

namespace Derivation

variable {R : Type u} [CommRing R] [IsRegularRing R] {f : R}

end Derivation
